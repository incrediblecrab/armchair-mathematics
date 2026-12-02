REPORT:

No counterexample. In all **2,197,361** cases with \(8\le d\le24\), \(k\in\{3,5,7\}\), and \(kd\ge40\), the immediate predecessor of \(b=U^k\) differed from \(b\) at exactly bit **\(2d-1\)**, counted from the left. The observed formula also rules out this hypothesis for **every** nonconstant primitive odd-weight root and every odd \(k\ge3\). It does not settle the conjecture for other successors.

**Exact certificate for the widest tested gap.** Take \(U=\texttt{011101010111011101110111}\), \(d=24\), \(k=7\). Let \(V\) be \(U\) with its penultimate bit flipped. The endpoints are \(a=UVU^5\) and \(b=U^7\). Their displayed ranks are their rotation minima:
```text
A = 131019323313978093535008694966274253967184200358490
B = 131019323313979024483292944483592180520306559526309
T(A) = 196007
T(B) = 195839
```
The predecessor has least period 168, so its primitive root is \(a\) itself, of weight 118. The difference \(T(A)-T(B)=168\) counts precisely its distinct rotations, leaving no intervening necklace. For shift \(j\bmod24\), the relative Hamming distance is 1 at \(j=0\), 99 at odd \(j\), 69 at \(j\equiv2\bmod4\), 13 at \(j=8\), and 15 otherwise. Thus both displayed-word and graph adjacency hold.

**Why the formula persists.** Use prefix-parity order throughout. A nonconstant minimum \(U\) ends in 1: otherwise moving its last zero to the front lengthens its initial zero run. Since \(U\) has odd weight, its rank ends in `01`. Thus \(V=g(\operatorname{rk}(U)+1)\) flips its penultimate bit. Crucially, \(V\) is also a rotation minimum. To see this, move the final 1 of \(U\) to the front to obtain its rotation maximum \(M\): this move reverses order among rotations ending in 1. Every proper suffix of \(M\) is at most its equal-length prefix, and equality requires odd weight. Indeed, an even border \(Z\) would give \(M=ZX=YZ\); primitivity and maximality give \(ZX>ZY\), hence \(X>Y\), whereas \(XZ\le M\) gives \(X\le Y\).

Flip the last bit of \(M\). Every proper suffix still ranks at most its prefix: an old tie decreases by one, and a new tie can arise only by increasing an even rank to an odd one. Thus every tie still has odd weight. These conditions imply maximality: when a rotated suffix ties the prefix, its odd parity reverses the comparison of the remaining prefix against the remaining suffix. Moving the leading 1 back to the end now gives \(V\), proving its minimality.

Set \(a=UVU^{k-2}\). Every unaligned \(d\)-window of \(a\) is a nontrivial rotation of \(U\) or a rotation of \(V\), hence exceeds \(U\). Among aligned starts, only \(a\) begins with \(UV\), which ranks immediately below \(UU\) because \(U\) is odd. Thus \(a\) is minimum.

Finally, suppose a minimum \(c\) intervened. Put \(H=UVU^\infty\) and \(G=U^\infty\). Then \(H<c^\infty<G\), and every rotation of \(c^\infty\) exceeds \(H\). Any such rotation in \((H,G)\) must begin with \(UV\) or \(UU\), since those prefix ranks are consecutive. Removing \(UV\) leaves a tail below \(G\) by odd parity and comparison with \(H\); removing \(UU\) does the same by even parity and comparison with \(G\). The tail is another rotation, so it remains in \((H,G)\). Iterating by \(2d\) therefore finds \(U\) at every aligned block start, since \(k\) is odd. This forces \(c=U^k=b\), a contradiction.
