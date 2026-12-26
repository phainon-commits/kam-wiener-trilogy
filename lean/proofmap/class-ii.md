# Paper II class theorem

The positive statement reuses the crossing and curvature estimates in
`KAM.II.FixedClass`. Its constants are chosen before the rotation once
the Diophantine constant is fixed. The criterion allows equality.

For strict failure, `Jump.class_obstruction` supplies a single rotation in
the class with an unbounded fixed-rotation test. `class_negative` rules
out the linear law using the lower recovery sandwich and necessity.
`class_diverges_of_obstruction` also constructs an explicit sequence
through the existence proof. For each natural index it chooses a decreasing
radius and a window violating the envelope bound. The bound for small
cutoffs ensures the chosen cutoff tends to infinity. The lower sandwich
then makes the normalized recovery error tend to positive infinity.

`th_class_of_estimates` assembles the quantified equivalence, the uniform
positive law, and the negative sequential statement. The final entry point
specializes its envelope estimate to the arithmetic recovery theorem.
