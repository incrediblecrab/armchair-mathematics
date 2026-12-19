REPORT:
No counterexample at \(L=17,\ n=59\). All **1,048,653 consecutive pairs** in the shortest-even-gap-16 stratum, and both edges crossing its boundaries, passed the stronger test: their first-occurrence words differ in exactly one bit.

The 78 three-even-gap necklaces form just three runs among the \(2^{20}\) one-even-gap necklaces: 64 before the first, 8 after exactly 524,288, and 6 after the last. For all 79 distinct internal edges touching these runs and both boundary edges, the endpoint ranks \(r<s\) were verified as rotation minima, and \(H(r+1)=H(s)\) certified full-order consecutiveness. The remaining 1,048,574 edges are consecutive subcube steps: incrementing the index flips a contiguous suffix of binary rank bits, hence exactly one Gray bit.

The largest gap between the two types has \(r=192152484589513386\) and \(s=192152484589688149\). Despite the rank difference of 174,763, the exact certificate is \(H(r+1)=H(s)=1048585\) and \(g(r)\oplus g(s)=2^{18}\). Thus interleaving does occur, but it does not break adjacency at this parameter. The evidence favors the conjecture in this stratum; it does not settle other lengths or profiles.
