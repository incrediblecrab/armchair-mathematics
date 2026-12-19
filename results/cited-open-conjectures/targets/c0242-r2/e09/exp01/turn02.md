REPORT: No five-site counterexample exists in the tested range: five selected weights at \(8192\le n\le8256\), or five jumps at \(8193\le n\le8257\).

Across all 65 binomial rows \(8192\le N\le8256\), the compatibility graphs contained **904,573 edges and 1,118,896 triangles**. Reflection puts the median site \(b_2\) in the left half, so every possible five-site configuration is represented. For each triangle, I interpolated the required quadratic in \(t=X-b_2\) using exact integer arithmetic. Two distinct remaining sites would give positive integer roots with an integer sum between \(3\) and \(2(N-b_2)-1\). **Zero triangles passed this necessary test**, so no profile reached the forward-difference certificate stage.

The five-site hypothesis is ruled out in these rows. This supports the conjecture but does not settle it for unrestricted profiles.
