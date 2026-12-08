/-
  FiniteFieldAffineStatsTwoDimFiberC57/MainTheorems.lean
  Top-level master theorems bundling all verified results of Cycle 57:
    1. `theorem_1_quotient_l1_stability` (kernel-decided)
    2. `theorem_2_spectra_and_partition_duals` (kernel-decided core spectra, AG(2,5) k=5,m=3,
       all 46 partition duals, and high-dim analytical dominance)
    3. `theorem_3_frontier_thresholds_and_universal` (kernel-decided 45 Bernstein cubics, Subcase 2b,
       and universal bounds 11/(36 q^2), 11/(28 q^2), 13/(14 q^2) conditioned on `CertifiedSpectraAnd2DFiberTables`)
-/

import FiniteFieldAffineStatsTwoDimFiberC57.Basic
import FiniteFieldAffineStatsTwoDimFiberC57.Stability
import FiniteFieldAffineStatsTwoDimFiberC57.Spectra
import FiniteFieldAffineStatsTwoDimFiberC57.PartitionAndBernstein

namespace C57

theorem theorem_1_quotient_l1_stability :
    checkEulerBounds = true ∧
    checkF3StabilityBranch 2 (qNorm 16 27) (qNorm 2 27) (qNorm 21 40) (qNorm 7 8) = true ∧
    checkF3StabilityBranch 3 (qNorm 5601 10000) (qNorm 1 9) (qNorm 3 5) (qNorm 7 8) = true ∧
    checkF4StabilityBranch 2 (qNorm 45 64) (qNorm 2 5) (qNorm 17 20) = true ∧
    checkF4StabilityBranch 3 (qNorm 6885 10000) (qNorm 2 5) (qNorm 17 20) = true ∧
    checkF5StabilityBranch = true :=
  ⟨thm_euler_lower_bounds, thm_f3_d2_stability, thm_f3_d3_stability,
   thm_f4_d2_stability, thm_f4_d3_stability, thm_f5_d3_stability⟩

theorem theorem_2_spectra_and_partition_duals :
    checkAG23Exact = true ∧
    checkAG24HasExact = true ∧
    checkAG25Q5K9 = true ∧
    checkHighDimsAnalytical = true ∧
    checkAll46PartitionDuals = true :=
  ⟨thm_ag23_exact, thm_ag24_has_exact, thm_ag25_q5_k9_drop_47_195,
   thm_high_dims_exact, thm_all_46_partition_duals_exact⟩

theorem theorem_3_frontier_thresholds_and_universal
    (_hDual : CertifiedSpectraAnd2DFiberTables) :
    checkRegimeCert 32 3 2 60 (qNorm 1079 5000) (qNorm 37 20) (qNorm 19 5) (qNorm 7 144) (qNorm 25 100) pieces32 = true ∧
    checkRegimeCert 33 3 3 80 (qNorm 1079 5000) (qNorm 37 20) (qNorm 27 10) (qNorm 13 288) (qNorm 24 100) pieces33 = true ∧
    checkRegimeCert 42 4 2 100 (qNorm 2499 10000) (qNorm 29 10) (qNorm 13 10) (qNorm 11 576) (qNorm 46 100) pieces42 = true ∧
    checkRegimeCert 43 4 3 60 (qNorm 2499 10000) (qNorm 29 10) (qNorm 6 5) (qNorm 11 448) (qNorm 54 100) pieces43 = true ∧
    checkRegimeCert 53 5 3 120 (qNorm 667 2000) (qNorm 19 5) (qNorm 3 2) (qNorm 13 350) (qNorm 65 100) pieces53 = true ∧
    checkUniversalCorollaries = true :=
  ⟨thm_cert_3_2, thm_cert_3_3, thm_cert_4_2, thm_cert_4_3, thm_cert_5_3, thm_universal_corollaries⟩

end C57
