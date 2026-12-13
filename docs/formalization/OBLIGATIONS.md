# Proof obligations

[Return to the proof map](PROOF_MAP.md) · [Current checks](STATUS.md)

**Connected** means used by the named entry under the stated hypotheses.
**Independent** means proved, with no use claimed by that entry.
**Draft** is a written argument requiring formal proof. **Replay** indicates
external evidence whose logical interpretation and kernel verification are
outstanding. **Open** indicates a missing result. **Superseded** and
**refuted** apply to a specific route or statement, never to a larger
conjecture by implication.

## Statements on real point sets

| ID | State | Acceptance test and next step |
|---|---|---|
| B-STD | Independent | Rebuild the [Std targets](AUDIT.md) in a fresh directory, check the import order and inspect the axiom reports. Preserve independent and historical targets. |
| B-MAP | Connected to the inventory | Maintain an acyclic [dependency map](PROOF_MAP.md), link to each branch contract and distinguish the archive from the current proof. |
| C-REAL | [Connected](../../Orchard/RealAdapters.lean) | Pin Lean and Mathlib. Instantiate [the determinant](../../research/triples/orchard_determinant.lean) and [ordered matrices](../../research/triples/orchard_plane_matrix.lean) over the same real field. Check the chosen instances and axioms. |
| D1-LINE | [Connected](../../Orchard/Lines.lean) | Define `Orchard.Point` as a pair of reals. Prove `Orchard.line_unique` for two distinct points on an affine line, including vertical lines. |
| D1-COUNT | [Connected](../../Orchard/PairCount.lean) | Take the image of all ordered distinct pairs of $S$ under the line map. Filter by the cardinality of $S\cap\ell$. Show that every affine line with at least two originals occurs exactly once. Define the attainable values and their greatest element statement. |
| D1-CHART | [Connected](../../Orchard/Chart.lean) | Choose an affine chart avoiding any given finite set of nonzero homogeneous vectors. Prove distinctness under nonproportionality, invariance under nonzero scaling and equivalence of the collinearity tests. |
| D1-TRIG | [Connected](../../Orchard/CyclicPoints.lean) | Specialize [the cubic identity](../../research/triples/cubic.md) at $\pi j/n$. Derive that distinct triples are collinear exactly when their sum vanishes modulo $n$, and that there is no fourth original. |
| D1-CYCLE | [Connected](../../Orchard/Lower.lean) | Count ordered solutions, subtract the union of the three coincidence events, prove the three-torsion count and six-to-one line count. Produce a finite real witness of size $n$ and exact value $F(n)$ for every $n>0$. |
| D2-BUDGET | [Connected](DEFECTS.md) | [`Violates.budget`](../../Orchard/Budget.lean) supplies the signed pair equation. [`defects_cut`](../../Orchard/Cuts.lean) and [low degrees](../../Orchard/Sparse.lean) give cut identities, parity, leaves and isolated vertices. The line cap holds at $n\ge7$. |
| D2-ORDER | Open | Construct the projective dual or antipodal lift, rotations, adjacent intersections, face walks and incidence multiplicities. Handle a pencil, a near-pencil, repeated edges and all infinite directions before using Euler or Melchior. |
| D2-STARS | Draft | Obtain the six directions, [strips](../descent/one-sided-strips.md), regular vertices and [defect signs](../../research/triples/defect.md) from that same arrangement. |

## From geometry to the existing entries

| ID | State | Acceptance test and next step |
|---|---|---|
| G-ROWS | Draft | Construct a finite family of all relevant smooth intersections. Prove the marking equivalence in [the affine audit](GEOMETRY.md), including the possible singular original. |
| G-MATRIX | Independent lemmas | Convert ordered rows to [`Family`](../../research/triples/orchard_reduction.lean) with the same columns, incidences and row sizes. Preserve the strict lower bound and the actual/reference column bound. |
| G-BILLS | Open | Fund every eligible price using the same real family, choices, cuts and stock. Prove the common denominators and signs once using [the existing certificate](../../research/triples/orchard_incidence.lean). |
| D3-CURVE | Independent lemmas | Select genuine cubics through the required supports. Derive proportionality or intersection bounds, identify line factors and handle smoothness and the missing grid point using [the algebra inventory](GEOMETRY.md). |
| D3-GROUP | Draft | Establish the required group and real projection model of each integral cubic. Include singular cases, fibre sizes, the fixed collinear sum and the ordinary-line count. Start by proving the finite closed-coset case separately. |
| D3-LOSS | Draft | Derive the actual translations, reflection losses, subgroup, holes and reinsertion counts of [the smooth branch](../../research/triples/orchard_branches.lean) and [the quarter bound](../../research/triples/quarter.md). |
| D3-ARC | Draft | Supply the character, finite Fourier estimate, projection to a circle, disjoint defects, common label and arc pattern for [the angular branch](../../research/triples/fibres-75.md) and [regional tests](../../research/triples/spectrum.md). |
| G-TAIL | Open | Starting with a real violation at $n\ge1400$, supply either the smooth cases or all the hypotheses of [`tail_exclusion`](../../research/triples/orchard_all.lean). Separate total cubic occupancy from smooth occupancy. |
| D4-LOCAL | Draft | Prove every case split, cost and compensation in [the geometry review](../../research/triples/geometry-audit.md). Establish nonzero denominators, signs, ordering and disjoint charges on actual objects. |
| D5-COST | Replay | Refer to [the finite ledger](FINITE.md) for each interval. Certify potentials, allocation and optimization bounds for all legal inputs. Connect each universal inequality to its consumer. |
| D6-UPPER | Open | Prove the upper bound directly for every finite real set in each covered interval. First close G-TAIL, then the late finite branch, then progressively earlier branches. |
| D6-MAX | Open | Combine D1-CYCLE and D6-UPPER as an `IsGreatest` assertion and check the type, transitive axioms and clean rebuild. |
| S-CONSTR | [Connected](REAL.md) | The cyclic lower bound holds at positive sizes. At 19 the separate example gives 52 and implies the threshold lower bound. |
| S-EDIT | [Connected](DEFECTS.md) | Insertion, deletion, connector corrections and bounds for several edits apply to real configurations. |
| S19-RETAIN | [Connected](../../Orchard/NineteenRetention.lean) | For each minimum retention from 16 to 19, the greatest triple count among 20-point sets retaining that many points of the specified example is 55. |
| D7 | Replay and drafts | Close [S-CONSTR, S-CERT and S17–S23](SMALL_CASES.md) separately, with exact constructions, complete classifications and a proved checking procedure. |
| E-OPT | Open | After formalizing existing results, prove a continuous equality and an actual failure one step below it. The [19-point example](SMALL_CASES.md) only forces $N\ge20$. |

## Numerical and historical distinctions

* **Connected.** [`exclude_from_75`](../../research/triples/orchard_75.lean)
  proves the numerical contradiction. Its conditional upper and maximum
  corollaries have additional assumptions. The integer proof neither
  constructs a real set nor supplies the reduction.
* **Refuted implication.** Failure of the small-complement test alone does
  not imply the stronger linear lower bound on an exterior count used in
  an older large-cubic lemma. See the arithmetic example in [G-TAIL](GEOMETRY.md#g-tail--the-range-from-1400).
* **Superseded as a continuous numerical route.** The [historical descent](../descent/README.md)
  and [the large threshold verifier](../../research/orchard_threshold.lean)
  survive as cross-checks. No path from a stronger abstract exclusion back
  to those geometric reductions is implicit.
