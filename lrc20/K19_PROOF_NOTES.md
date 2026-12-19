# Nineteen moving speeds and a stationary runner

The target is HypH 20. In the integer formulation, for nineteen positive integer speeds there is a common time at which the distance of each multiple to the nearest integer is at least 1/20. The Lean composition is LadderTrial1.physical497 in ../compare497/Priced.lean. The following identifies its inputs and the final contradiction. The native searches and the geometric arguments are external to Lean.

## Predecessor induction

Read ../join497/README.md together with ../geometry497/BRIDGE.md. At moving counts 10 through 15 the argument supplies FlatInput. At 16 through 18 use High96, retaining the surviving subset in the anisotropic estimate. The earlier clearance theorem is used at each successor. The two Dyadic statements concern the **product** of the residues at modulus 1024. For 17 speeds the required divisor is 64 and for 18 it is 128. Both native implementations reproduced the archived outputs in the shape directory under precede19, using prices.py --native. Its printed historical inventory predates the final omissions.

For ten speeds use the 19 TenGrid searches. For eleven through eighteen use the 478 Grid instances listed by the compiled plans. The exact crosswalk is ../predecessors497/census.json. The searches test strict badness, so an equality at the target distance is allowed. The historical support and tree arguments are in history16, history17 and history18. Applying the ladder yields HypH 19.

## Arithmetic at the final count

Suppose a counterexample exists. The reduction in the ladder gives a primitive injective one. Write P for the product, H for the least common multiple and S for the sum of squares. Parity leaves at most 17 even entries. Under this condition the direct tests give the 89 divisors of H, including 167 and 163. Apply the implications in ../inputs92/REPLAY.md in order, adjoining 97, 109 and 67. Reciprocal clocks supply the base through 20. For the extra prime-power requirement use Bound1536 from ../ternary4/bundle/PROOF.md. Its alternatives are 128 or 3^18 dividing the gcd product when a coordinate is divisible by 16 and there is no clear clock. The arithmetic in Priced.lean combines the alternatives and the prime information to give P ≥ C, where C is the trial value B = M/(127·131). Neither 127 nor 131 is required as a terminal test.

## Physical comparison

Use the unimodular completion of the relation lattice in ../physical_cell/README.md. Take leading Gram determinants d₀ through d₁₈ with d₀ = 1. Primitivity gives d₁₈ = S. Consequently the product t of the ratios dᵢ/dᵢ₊₁ is 1/S. With P ≥ C the scalar in DataAt is

    Y = 19^19 (C/P)^2 P²/S^19 = C²(19t)^19.

The speed envelope of ../physical497/README.md gives Y ≤ (19/20)^95. The 2,560 slots cover the scalar strips through the final unbounded tail, the first spacing and all admissible masses. Use the sorted mass estimates in ../mass497/TAIL.md. For each compatible slot, retain its mass and scalar constraints when refining the first spacing. The 2,852 resulting intervals use the proportional-class estimate of ../minor497/TERMINAL.md, the rank induction of ../direct497/README.md and the plane checks of ../direct497/FLAGS.md. This is where the bound on every class present, including in auxiliary rational spaces, is needed.

For each interval and band the assignment in ../compare497/README.md chooses a sufficient comparison. The transfer argument in ../worker497/TRANSFER.md and the integer calculation in ../spacing497/README.md turn its row inequalities into the Lower condition p ≤ 10^270 t. This requires every row of the chosen alternative. The existence of a single passing row would not suffice.

## Final contradiction and sensitivity

Take the compatible slot with upper scalar index i. Then

    C²(19p)^19 20^i ≤ 10^5130 Y 20^i ≤ 10^5130 19^i.

The reverse strict inequality holds for every one of the 925 distinct pairs. This contradicts the existence of the counterexample. The Lean calculation every_floor checks these strict inequalities. Run floors.py to reproduce them directly with integers from the Lean source and the physical slots.

For each pair the least integer trial value passing this last comparison is one plus the integer square root of floor(19^i 10^5130 / (20^i (19p)^19)). The maximum equals C exactly. One maximizing pair has i = 193 and belongs to zero-based slots 101, 145, 189, 335 and 349. Thus the fixed floor table has no integer slack for lowering C. This calculation does not exclude a stronger bound after recomputing the floors or changing the comparison.

## Retaining the worker target

The five slots above represent one maximizing pair. In total, 896 pairs, 2,531 slots and 2,823 refined intervals fail the final strict test at C−1 with the printed floors. See sensitivity.py and sensitivity.json. The two triples on each line count pairs, slots and intervals, first with the printed floors and then with the worker targets.

There is a small improvement available without changing the spacing computation. Its success condition is a scaled product at least m·2^e in units where each of eighteen spacings has been multiplied by 10^12. Consequently the actual lower bound on 10^270 t is p′ = m·2^e·10^54. Every p′ is an integer, agrees across occurrences of its pair and is at least p. Replacing p by p′ permits a uniform X strictly below C in the final numerical comparison. Retained.lean checks all 925 triples by kernel reduction without axioms. The generator retained.py checks the correspondence with the worker file. Index 2021 now limits the comparison.

In detail, for any positive height Z satisfying Y = Z²(19t)^19, the upper scalar test Y ≤ (19/20)^i and the worker bound p′ ≤ 10^270 t imply Z < X. The relative improvement (C−X)/C is approximately 1.78·10⁻¹⁷. Applying this to the original trial Z=C suffices for the same contradiction. This strengthens the last numerical implication only. It does not remove a prime premise or establish the inputs at a different normalization. Even reducing the height by one part per trillion would require new bounds for 896 pairs.
