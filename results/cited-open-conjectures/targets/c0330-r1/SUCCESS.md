Verifier confirmed a counterexample.

CONSTRUCTION:
For the quoted definition only: set k=s=3 and n=6. Take the graph on {1,2,3,4,5,6} with no edges for K3 ∨ P3, and the graph on {1,2,3} with no edges for P3.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"The equality fails under the quoted definition, which quantifies over existing edges. This does not refute the standard conjecture: adding a missing edge to either edgeless witness still leaves it without its target.","certificate":"Take k=s=3 and n=6=a_3+s. Use the edgeless graphs on {1,2,3,4,5,6} and {1,2,3}, respectively. Their targets K3 ∨ P3 and P3 have 14 and 2 edges, so neither host contains its target. Each host has zero existing edges to test, so both satisfy the quoted saturation condition vacuously. Zero edges is therefore the exact minimum in each case. Enumeration of all 32768 and 8 labeled graphs, respectively, found only the edgeless graph saturated in each case. Thus the left side is 0 and the right side is 3+3(6−3)+0=12."}

