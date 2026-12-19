REPORT:
**Exactly 2 of the 12 heavy edges are critical in every expanding completion of the prescribed forest with both twin plants.** They are always the two marked leaf edges. The duplicate-row mechanism works, but none of the other ten edges can acquire a witness. This rules out the tested family, not the general \(k=3\) counterexample.

On each shore, all 145,753 canonical mixed blocks with the required degrees passed high-subset expansion; 35,941 also passed low-subset expansion. Every survivor had the same single-edge witness mask. This exhausts the possible witnesses: if a rectangle with a unique heavy entry contains low vertices on both sides, expansion of its two low subsets bounds its row-plus-column count by \(9+9-2\cdot3+3=15\), one short of the required 16. Thus one side must be all high. Pairing the two shore masks gave exactly two witnesses in all \(35{,}941^2=1{,}291{,}755{,}481\) ordered block pairs, independently of the low-low pairing and compatible mixed matching.

One attaining digraph has the following out-neighbor lists, in vertex order \(0,\ldots,17\):
```text
1,15,16,17 / 2,7,8,16 / 3,5,14,15 / 0,4,6,11 / 5,6,11,12 / 0,6,11,13
0,4,5,13 / 1,2,3,8 / 1,2,3,7 / 8,10,12 / 7,9,12 / 9,10,12
9,10,13 / 9,10,17 / 4,16,17 / 11,14,17 / 13,14,15 / 14,15,16
```
It passed all 172 vertex-deletion sets of size at most two and has nine vertices of each degree type \((4,3)\) and \((3,4)\). Exactly **53 of 63 arcs** are critical. For \(1\to16\), take \(L=\{1,7,8\}\), \(S=\{2,3\}\); for \(4\to12\), take \(R=\{9,10,12\}\), \(S=\{11,13\}\). In each case the unspecified side is the complement and the indicated arc is the sole \(L\to R\) crossing. The ten remaining heavy arcs are dispensable, so this is not a counterexample.
