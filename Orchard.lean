import Orchard.Lower
import Orchard.NineteenResult
import Orchard.NineteenChart
import Orchard.Sparse
import Orchard.NineteenRetention
import Orchard.Sylvester
import Orchard.SmallEven
import Orchard.NineteenOverlap
import Orchard.RowFamily
import Orchard.StripSystem
import Orchard.QuarterUpper
import Orchard.Restore
import Orchard.StarGroup
import Orchard.Polar
import Orchard.Chord

/-!
# The real orchard problem

`Orchard.cyclic_lower` gives a real witness for every positive size.
`Orchard.Nineteen.threshold_lower` gives an obstruction to starting the
formula below 20. `Orchard.Nineteen.best_retaining` fixes the maximum
at 55 among 20-point sets retaining at least 16 points of this example.
`Orchard.Violates.budget` and `Orchard.defects_cut` apply to actual
configurations. The general upper bound is a separate obligation.
-/
