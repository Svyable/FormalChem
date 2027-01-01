module

import FormalChem.Foundations.ReferenceGainRecovery
import Mathlib.Tactic.NormNum

namespace FormalChemTest.ReferenceGainRecovery

open FormalChem.Foundations.ReferenceGainRecovery

/-- A reference with error 1/4 reduces the gain range [1,3] to effective [1,3/2].
With sample cap six and sample error 1/2 the diameter drops from 13/3 to 8/3. -/
theorem calibrated_diameter : diameter 1 3 6 1 (1 / 4) (1 / 2) = 8 / 3 ∧
    diameter 1 3 6 1 1 (1 / 2) = 13 / 3 := by
  norm_num [diameter, effectiveUpper, min_def]

/-- The sharp pair shares reference reading 5/4 and sample reading 11/2. -/
theorem sharp_pair :
    reading 1 3 6 1 (1 / 4) (1 / 2) (3 / 2, 10 / 3) (5 / 4, 11 / 2) ∧
    reading 1 3 6 1 (1 / 4) (1 / 2) (1, 6) (5 / 4, 11 / 2) := by
  norm_num [reading, abs_of_nonneg, abs_of_nonpos]

end FormalChemTest.ReferenceGainRecovery
