module

import FormalChem.AnalyticalChemistry.IsotopeDilutionTwoAliquots
import Mathlib.Tactic.NormNum

/-! Exact two-aliquot isotope dilution arithmetic and a missing-measurement control. -/

namespace FormalChemTest.IsotopeDilutionTwoAliquots

open FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry
open FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.TwoAliquots

/-- Six units at isotope ratio one, mixed with spike totals four and eight at ratio three. -/
theorem readings : blendRatio 6 4 1 3 = 3 / 2 ∧ blendRatio 6 8 1 3 = 9 / 5 := by
  norm_num [blendRatio, denominatorAmount]

/-- The native recovery theorem reconstructs the two sample parameters from these ratios. -/
theorem recovered : recoveredAmount 4 8 3 (3 / 2) (9 / 5) = 6 ∧
    recoveredSampleRatio 4 8 3 (3 / 2) (9 / 5) = 1 := by
  have h := amount_and_ratio_recovery (a := 6) (b₁ := 4) (b₂ := 8) (x := 1) (y := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [readings.1, readings.2] at h

/-- A different positive pair agrees at the first spike but is separated by the second. -/
theorem second_reading_separates :
    blendRatio 6 4 1 3 = blendRatio (9 / 4) 4 (1 / 2) 3 ∧
    blendRatio 6 8 1 3 ≠ blendRatio (9 / 4) 8 (1 / 2) 3 := by
  norm_num [blendRatio, denominatorAmount]

end FormalChemTest.IsotopeDilutionTwoAliquots
