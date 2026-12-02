```python
import base64, collections, itertools, operator, zlib
from functools import reduce

packed = 'c-l?Wv2N@z3`9|E#TiLPx^(H%z5oBehsDA^aYY!SIOJUM^?HBv{$5WQVTDV$g-3WjVcZZm#0_yn+z>ZZTBTK5rB&K;b~(G8UCwR?wgcON<L~kJdcx=}dW+tox9BZ;i{7HQ=q-AS-lDhYEqaUIqPOTRdW+slLun`trJ*#GhSE?PN<(R=!b{q6b~(G8-A@=ALPPFq1LcA8KzX1%P#!1`ln2TK<$>}*d7wN{9w-l#2g(EGf$~6kpgd3>C=Zke$^+$r@<90=e*JsG@82i<`SGG7tZ)gp@CYx9K$<zk9AXYJhnPdmA?6Tsh&jX@Vh%Bfm_y8=M3%@BSt3hhi7b&NvP721Kctq(5?LZk<Wg;^wp3fHE!CE4OSPriQf;ZWrEO_j+LpGZ9e>aBHy{WI0)l`bAP5Kof`A|(2nYg#fFK|U2*U2LJM0d-!|t#<><+ub?mvqu><+ub?l3lt4P(RDFgA=0W5d|6Ff0rUOK<5dy(O}gm9kP+%1T+uslw|CbEl03GWNsR1mkUvS2*|`cz(9vvCf3g4L4_lhtD#)tewlQ5kB|c(-|Fq7QylQk7s;&#>cz4yoC$(!uzr}>IbtIW)Dy=pq~HEZ!-7'
raw = zlib.decompress(base64.b85decode(packed))
assert len(raw) == 231*11
V = range(49)
add = [[(a%7+b%7)%7 + 7*((a//7+b//7)%7) for b in V] for a in V]
mul = [[(k*(a%7))%7 + 7*((k*(a//7))%7) for a in V] for k in range(7)]
neg = mul[6]
xor = lambda J: reduce(operator.xor, (i+1 for i in J), 0)
quads = [J for J in itertools.combinations(range(7),4) if xor(J)==0]
odd = [[J for k in (3,5,1,7) for J in itertools.combinations(range(7),k)
        if xor(J)==r] for r in range(8)]
assert len(quads)==7 and all(any(len(J)==3 for J in row) for row in odd)
A = [[int(i in J) for i in range(7)] for J in quads]
B = [row+[int(i==j) for j in range(7)] for i,row in enumerate(A)]
for j in range(7):
    i = next(i for i in range(j,7) if B[i][j])
    B[i], B[j] = B[j], B[i]
    u = pow(B[j][j],-1,7)
    B[j] = [x*u%7 for x in B[j]]
    for i in range(7):
        if i!=j:
            u = B[i][j]
            B[i] = [(x-u*y)%7 for x,y in zip(B[i],B[j])]
inv = [row[7:] for row in B]
assert all(sum(row)%7==2 for row in inv)
forms = [[(a%7+c*(a//7))%7 for a in V] for c in range(7)] + [[a//7 for a in V]]

classes, symbolic, enumerated, triple_ok, endpoint_ok = (collections.Counter() for _ in range(5))
first = None
for pos in range(0,len(raw),11):
    q = raw[pos:pos+11]
    dp = [{0}] + [set() for _ in q]
    for i,g in enumerate(q,1):
        for k in range(i,0,-1):
            dp[k].update(add[g][s] for s in dp[k-1])
    assert all(0 not in layer for layer in dp[1:])
    H = sorted(set(V)-set.union(*dp))
    h = len(H)
    classes[h] += 1

    # After breaking a zero pair, 12 complete pairs still realize every
    # subset sum of Q. If f(H)={c} with c!=0, the quadruple equations
    # give every singleton projection s=-c/4. For the broken pair's label
    # choose a matching triple. Both endpoint choices would have to fail:
    # -3s+f(a)=-3s-f(a)=c, forcing -3s=c=-4s, impossible.
    if any(f[H[0]] and all(f[t]==f[H[0]] for t in H) for f in forms):
        symbolic[h] += h**7
        continue

    assert h<=2
    # For an odd singleton subset J, take one endpoint and k complete
    # pairs from 0^12 Q, where k=(27-|J|)/2. Mask both orientations.
    masks = {}
    for j in (1,3,5,7):
        k = (27-j)//2
        holes = set(V)-set.union(*dp[max(0,k-12):min(11,k)+1])
        masks[j] = [sum(1<<a for a in V if add[neg[s]][a] in holes
                        and add[neg[s]][neg[a]] in holes) for s in V]
    for targets in itertools.product(H,repeat=7):
        enumerated[h] += 1
        z = tuple(reduce(lambda a,b:add[a][b],
                         (mul[-c%7][t] for c,t in zip(row,targets)),0) for row in inv)
        ss = lambda J: reduce(lambda a,i:add[a][z[i]],J,0)
        assert tuple(neg[ss(J)] for J in quads)==targets
        for r, row in enumerate(odd):
            mask = (1<<49)-1
            for J in row:
                if len(J)!=3: break
                mask &= masks[3][ss(J)]
                if not mask: break
            if not mask: continue
            triple_ok[h] += 1
            for J in row:
                if len(J)!=3:
                    mask &= masks[len(J)][ss(J)]
                    if not mask: break
            if mask:
                endpoint_ok[h] += mask.bit_count()
                if first is None:
                    first = (list(q),z,r,[a for a in V if mask>>a&1])
print("h, Q classes, assignments ruled out by affine certificate, explicitly enumerated assignments,")
print("  surviving (assignment,label) after triples, surviving (assignment,label,oriented endpoint) after all odd subsets:")
for h in sorted(classes):
    print(h,classes[h],symbolic[h],enumerated[h],triple_ok[h],endpoint_ok[h])
assert sum(symbolic.values())+sum(enumerated.values())==54370640
print("first split-pair survivor:",first)
```
