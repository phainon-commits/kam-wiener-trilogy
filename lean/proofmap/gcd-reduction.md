# Paper II — singleton denominator reduction

GcdReduceBase defines denominatorMaximum using the first N+1 convergent indices, keeping exactly rows with denominator at most N and assigning zero to the others. CF.den_gt guarantees that no eligible row is left out. The initial denominator can repeat. Fixed.all_W bounds both occurrences by the weight from the actual divisor. Both maxima vanish for N zero.

GcdReduceRows uses the bracket of each positive observed index. At multiples the elementary gcd divisibility inequality and the monotonicity of the curvature weight suffice. There is no need for equality between a rounded rational and its convergent. At nonmultiples, the second coordinate in the unimodular basis is a nonzero integer. The coordinate identity and best approximation imply that the reciprocal chord is at most the index. This gives the remainder k to the power 4-r.

GcdReduceOld splits at regularity four. In the upper range row one pays the remainder. In the lower range the Diophantine estimate on Q and the inequality τ(5-r) ≤ 2 show that multiplying the remainder by N+1 costs at most a constant times P squared. GcdReduce absorbs this contribution through gain_rho. The result gcd_reduction compares the two envelopes uniformly in the rotation, cutoff and every positive radius at most one. No comparison of the raw maxima alone is claimed below regularity four.
