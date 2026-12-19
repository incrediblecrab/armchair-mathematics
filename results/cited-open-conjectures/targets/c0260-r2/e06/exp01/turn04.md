REPORT:

**No counterexample: every Petersen expansion in the hypothesis is \((1^2,2^4)\)-packing edge-colorable.** The certificate covers all \(384^{10}=69{,}712{,}754{,}611{,}742{,}420{,}055{,}883{,}776\) labeled assignments, including every deleted vertex and every port ordering. This rules out the proposed obstruction, not counterexamples outside this family.

The unrestricted enumeration found **2,208**, **2,832**, and **71,748** exact ordered boundary states for a deletion from \(K_4,K_{3,3}\), and Petersen, respectively. For seed 584, the deletion-orbit representatives \(0,1,2,16,18,19,23,26,27\) gave respectively \(110592,109656,110592,110592,110556,110592,108948,110592,109656\) states. Despite these differences, just **two exact profiles** suffice. Both have all pendants colored 0; the entries below are the strong colors on incident internal edges.

| Profile | Outgoing cycle port | Incoming cycle port | Spoke port | Supported at every root and ordering of |
|---|---|---|---|---|
| T | \(\{2\}\) | \(\{4\}\) | \(\{2,4\}\) | \(K_4\), Petersen, seed 584 |
| U | \(\{3\}\) | \(\{5\}\) | \(\{2,4\}\) | \(K_{3,3}\), seed 584 |

**Why the joins always work.** In NetworkX Petersen numbering, orient the cycles \((0,1,2,3,4)\) and \((5,7,9,6,8)\) cyclically. On the second cycle swap \(2\leftrightarrow3\) and \(4\leftrightarrow5\). Regardless of the profile at either end, every cycle join pairs a subset of \(\{2,3\}\) with a subset of \(\{4,5\}\); every spoke pairs \(\{2,4\}\) with \(\{3,5\}\). Replace the paired pendants by one edge of color 0. The join edges form a matching, and the disjoint strong sets exclude every new distance-two conflict across a join. All \(2^{10}=1,024\) profile words were also checked on expanded graphs by verifying the matching and induced-matching conditions directly.

**Rebuildable local witnesses.** For root 0 of \(K_4,K_{3,3}\), and Petersen in NetworkX numbering, assign the three roles in table order to the sorted ports. In lexicographic internal-edge order followed by the three pendants, witnesses are `124000`, `154312000`, and `120513424010000`, respectively. Root and port symmetries cover the other orderings.

For seed 584, these two words color the **intact** graph in lexicographic edge order:
```text
024351030424003015005143022025305005304115241040420530310425150230
025140510513542010311010534330210110142555214131321003414031010125
```
Taking their images under the seed’s 64 automorphisms was checked to cover **all 264 ordered deletions**: after deleting the specified root, the internal color pairs at the three requested ports are \(\{o,\alpha\},\{o,\beta\},\{\alpha,\beta\}\) for some ordinary \(o\) and distinct strong \(\alpha,\beta\). Rename these to \(1,2,4\), respectively, and use the other ordinary color, renamed 0, for the pendants. This realizes T and completes the family certificate without needing a separate coloring for each expansion.
