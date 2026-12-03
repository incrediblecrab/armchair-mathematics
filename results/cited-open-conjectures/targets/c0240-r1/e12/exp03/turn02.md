REPORT:

Neither order-33 target is a counterexample. Both have **exact maximum family size \(1{,}024\)** and density \(2^{-23}=2^{-|B|}\). The five-column kernel has clique number exactly 32: one host attains 32, and no 33-clique exists.

For the five-column target, the 33 hosts contributed \(33\cdot32=1{,}056\) even-word incidences. Their union \(K\) contained 760 distinct words, with counts \(1,33,297,330,99\) at weights \(0,2,4,6,8\). The 759 nonzero words formed 23 translation orbits.

The 33-clique exclusion needed no branching. Encoding bit positions as \(3j+r\), order the orbits by weight and then least mask. In any putative clique, normalize a pair from its highest difference orbit to \(0,a\), where \(a\) is the least mask in that orbit. The other 31 vertices must be common neighbors using only differences from that orbit or earlier ones. In 13 cases there were fewer than 31 candidates. In the other ten, greedy coloring in descending induced degree, breaking ties by increasing mask, used respectively \(15,15,12,14,12,14,16,14,14,30\) colors. None can contain the required 31-clique.

This bounds families under the paper’s definition: compatible omissions have their **union**, hence their symmetric difference, inside a host. The five-bit column labels \((1,2,4,8,16,1,2,4,8,16,31)\) are independent on every translated five-column support, so distinct realized parity vectors have distinct XOR labels. There are therefore at most 32 parity vectors. Within each vector, XOR by one member gives a kernel clique of size at most 32. For the four-column target, the corresponding parity labels \((1,2,3,4,6,8,9,5,10,7,12)\) give at most 16 vectors, and the supplied six-bit tensor map produced 64 distinct labels on every one of the 33 host kernels.

Thus the upper bounds are \(32\cdot32=16\cdot64=1{,}024\). All subsets of one ten-point host attain that size as omissions, including compatibility for self-pairs. The proposed search is closed for these two targets; it does not settle the general conjecture.
