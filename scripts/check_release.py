"""Validate the current package against the Git index, with live Lean output."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
TARGETS = ['Challenge.nonlinear_dyadic_split_record', 'Challenge.sa3_dual_and_allk_sa2']
COUNT = 13
ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return (ROOT/path).read_text(encoding="utf8")


def run(*cmd, source=None):
    p = subprocess.run(cmd, input=source, cwd=ROOT, capture_output=True, encoding="utf8")
    require(p.returncode == 0, p.stdout + p.stderr or str(cmd))
    return p.stdout + p.stderr


def parse(text, expected):
    pat = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|"
                     r"depends on axioms:\s*\[([^\]]+)\])")
    require(not pat.sub("", text).strip(), "Extra output in dependency report")
    data = pat.findall(text)
    require([name for name, _ in data] == expected, "Changed declarations or order")
    require(len(set(expected)) == len(expected) > 0, "Missing or repeated declarations")
    result = {}
    for name, raw in data:
        deps = [x.strip() for x in raw.split(",")] if raw else []
        require(set(deps) <= ALLOW and len(set(deps)) == len(deps), name)
        result[name] = set(deps)
    return result


def inventory():
    tracked = set(run("git", "ls-files", "-z").rstrip("\0").split("\0"))
    wanted = tracked - {"CHECKSUMS.sha256"}
    seen = set()
    for line in read("CHECKSUMS.sha256").splitlines():
        digest, name = line.split("  ", 1)
        require(name in wanted and name not in seen, "Unexpected path " + name)
        seen.add(name)
        p = ROOT/name
        require(p.is_file() and not p.is_symlink(), name)
        require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, name)
    require(seen == wanted, "Missing entries " + str(wanted - seen))
    return len(seen)


def main():
    cfg = json.loads(read("comparator.json"))
    targets = cfg["targets"]
    require(set(cfg["permitted_axioms"]) == ALLOW, "Changed axiom policy")
    require(targets == TARGETS, "Changed comparator targets")
    version = read("VERSION").strip().removeprefix("v")
    require(re.fullmatch(r"\d+\.\d+\.\d+", version), "Bad version")
    require(tomllib.loads(read("lakefile.toml"))["version"] == version, "Lake version")
    require(re.findall(r'^version: "([^"]+)"$', read("CITATION.cff"), re.M) == [version],
            "Citation version")
    print(f"Verified {inventory()} tracked file digests for {version}")
    template, solution = (read(cfg[k]) for k in ("challenge", "solution"))
    sig = r"^theorem (\w+)(.*?)(?= :=)"
    expected = re.findall(sig, template, re.M | re.S)
    require(["Challenge." + n for n, _ in expected] == targets, "Template names")
    require(re.findall(sig, solution, re.M | re.S) == expected, "Header mismatch")
    core = read(cfg["package"] + "/VerifyAxioms.lean")
    names = re.findall(r"^#print axioms (\S+)", core, re.M)
    require(len(names) == COUNT, "Unexpected core count")
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"]
    actual = run(*cmd, source=core)
    require(parse(actual, names) == parse(read("axioms.txt"), names), "Dependency drift")
    report = run(*cmd, source=solution + "\n" +
                 "".join(f"#print axioms {t}\n" for t in targets))
    parse(report, targets)
    print(actual.strip())
    print(report.strip())
    print(f"Checked {len(names)} library reports and {len(targets)} solution reports")


if __name__ == "__main__":
    main()
