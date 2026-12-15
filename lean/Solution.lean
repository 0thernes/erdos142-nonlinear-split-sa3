import NonlinearSplitSA3

namespace Challenge

open NonlinearSplitSA3.NonlinearSplit
open NonlinearSplitSA3.SA3Hierarchy

theorem nonlinear_dyadic_split_record :
    (∀ d b c l : Rat,
      0 ≤ d → d < 2 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      (2 - d) * c ≤ b + 2 * d → l ≤ 4 / 5 → l ≤ b + d →
      l ≤ phi4 b - phi4 c + (169 / 25) * (2 * d / (4 - d))) ∧
    (∀ (Φ : Rat → Rat) (C : Rat),
      (∀ d b c l : Rat,
        0 ≤ d → d < 2 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
        (2 - d) * c ≤ b + 2 * d → l ≤ 4 / 5 → l ≤ b + d →
        l ≤ Φ b - Φ c + C * (2 * d / (4 - d))) →
      (487729 : Rat) / 72240 ≤ C) ∧
    ((487729 : Rat) / 72240 < 169 / 25 ∧ (169 : Rat) / 25 < 34 / 5 ∧ (34 : Rat) / 5 < 7) := by
  refine ⟨fun d b c l hd0 hd2 hb0 hb1 hc0 hc1 hstep hl45 hlbd =>
    nonlinear_charge_bound_169_25 hd0 hd2 hb0 hb1 hc0 hc1 hstep hl45 hlbd,
    fun Φ C hvalid => universal_nonlinear_lower_bound Φ C hvalid,
    ⟨strict_linear_vs_nonlinear_separation.1,
     strict_linear_vs_nonlinear_separation.2.1,
     strict_linear_vs_nonlinear_separation.2.2.1⟩⟩

theorem sa3_dual_and_allk_sa2 :
    (∀ S : AffineSA3State, S.a ≤ (7776 : Rat) / 20165) ∧
    (∀ k : Int, 3 ≤ k → sa2Num k * sa2Q (k + 1) < sa2Num (k + 1) * sa2Q k) ∧
    (sa2Rate 3 = 6 / 13 ∧ sa2Rate 4 = 21 / 34 ∧ sa2Rate 7 = 186 / 229) ∧
    ((8 : Rat) / 21 < 952 / 2475 ∧ (952 : Rat) / 2475 < 7776 / 20165 ∧ (7776 : Rat) / 20165 < sa2Rate 3) := by
  refine ⟨fun S => sa3_affine_upper_7776_20165 S,
    fun k hk => sa2_strict_mono_int hk,
    ⟨sa2_exact_table.1, sa2_exact_table.2.1, sa2_exact_table.2.2.2.2.1⟩,
    ⟨sa3_refutation_and_hierarchy_chain.1,
     sa3_refutation_and_hierarchy_chain.2.2.1,
     sa3_refutation_and_hierarchy_chain.2.2.2.2.2.1⟩⟩

end Challenge
