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
import Orchard.CubicUpper
import Orchard.SmallOdd
import Orchard.KMEquality
import Orchard.SpectrumUpper
import Orchard.Melchior
import Orchard.StripCover
import Orchard.StripRun
import Orchard.SmallDiagonal
import Orchard.KMBoundary
import Orchard.ArcShort
import Orchard.ArcCounterexample

/-!
# The real orchard problem

`Orchard.cyclic_lower` gives a real witness for every positive size.
`Orchard.Nineteen.threshold_lower` gives an obstruction to starting the
formula below 20. `Orchard.Nineteen.best_retaining` fixes the maximum
at 55 among 20-point sets retaining at least 16 points of this example.
`Orchard.on_cubic_upper` and `Orchard.near_cubic_upper` give real upper
bounds on explicitly specified cubic regions. The general upper bound
is a separate obligation.
-/
