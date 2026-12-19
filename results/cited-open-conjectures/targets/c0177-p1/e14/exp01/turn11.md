```python
from itertools import permutations
from collections import Counter
import hashlib

# Project the saturated three-active-rail antichain onto actual end-cut
# requirements. Input flag 1 on each active rail is the conservative choice:
# a route valid with this flag also works when a cap supplies flag 0.
words = """
0 01 010 011 012 0100 0101 0102 0110 0120 0121 0122 01001 01002 01010 01011 01012 01020 01021 01022 01101 01102 01201 01202 01210 01211 01212 01220 01221 01222 010011 010012 010020 010021 010022 010101 010102 010110 010112 010120 010121 010122 010201 010202 010210 010211 010212 010220 010221 010222 011010 011011 011012 011020 011021 012010 012012 012020 012021 012022 012100 012101 012102 012110 012112 012120 012121 012200 012201 012202 012210 012212 012220 012221 0100122 0100201 0100202 0100210 0100211 0100212 0100221 0101012 0101021 0101100 0101101 0101120 0101200 0101201 0101202 0101210 0101211 0101212 0101220 0101221 0102010 0102011 0102020 0102021 0102100 0102101 0102102 0102111 0102112 0102120 0102121 0102200 0102201 0102202 0102210 0102212 0102220 0102221 0110100 0110101 0110102 0110110 0110120 0110200 0110201 0110202 0110210 0110212 0120100 0120101 0120102 0120121 0120200 0120201 0120202 0120220 0120221 0121000 0121002 0121010 0121012 0121020 0121021 0121101 0121120 0121121 0121201 0121202 0121210 0121212 0122001 0122002 0122010 0122012 0122020 0122021 0122101 0122102 0122120 0122121 0122202 0122212 01002111 01002112 01002120 01002121 01002212 01011010 01011011 01011012 01011020 01011021 01011201 01012000 01012001 01012002 01012010 01012012 01012020 01012021 01012022 01012101 01012102 01012110 01012120 01012121 01012122 01012201 01012202 01012210 01012212 01020101 01020102 01020201 01020202 01020212 01021002 01021010 01021012 01021021 01021120 01021201 01021210 01022001 01022010 01022012 01022020 01022021 01022102 01022201 01022202 01101002 01101010 01101012 01101020 01101021 01101201 01102002 01102010 01102012 01102020 01102021 01102022 01102121 01102122 01201001 01201010 01201020 01201021 01201022 01201212 01202010 01202011 01202012 01202020 01202021 01210020 01210021 01210101 01210102 01210120 01210121 01210201 01210202 01210210 01210212 01211012 01212021 01220101 01220102 01220121 01220201 01220202 01220210 01220212 01221012 01221212 01222020 01222021 010110101 010110102 010110120 010110201 010110210 010120010 010120012 010120020 010120021 010120102 010120121 010120201 010120202 010120210 010120212 010120220 010120221 010121010 010121012 010121020 010121021 010121102 010121201 010121202 010121210 010121212 010121220 010121221 010122010 010122012 010122020 010122021 010122101 010122102 010122120 010201010 010201012 010202012 010202020 010202021 010210120 010220102 011010102 011010201 011020102 011020201 011020202 011020212 012010202 012020101 012020102 012020120 012020201 012020202 012020210 012101210 012102020 012201010 012202021 012202120 012220202 0101101020 0101200101 0101202120 0101202121 0101210101 0101212020 0101212021 0101212101 0101212120 0101212202 0101220102 0101220202 0102020201 0102020202 0102020210 01020202021
""".split()
assert len(set(words)) == len(words) == 334
T=[(a,b,d) for a in range(4) for b in range(4) if a!=b
   for d in range(int(3 in (a,b)),2)]
ls=[(0,1),(0,2),(1,2)]
def step(t,u):
    a,x,d=t; b,y,e=u
    if x==y:return []
    out=[]
    for h in range(4):
        for k in range(4):
            X=(a,x,y,h); Y=(b,y,x,k)
            if h==x or k==y or X.count(2)>1 or Y.count(2)>1:continue
            f=X.count(3);g=Y.count(3)
            if f+g-(x==3)-(y==3)>1:continue
            if d+f-(a==3)-(x==3)>1 or e+g-(b==3)-(y==3)>1:continue
            out.append((T.index((x,h,f)),T.index((y,k,g))))
    return out

N=18**3
def digits(s):return (s%18,s//18%18,s//324)
pw=(1,18,324)
go=[[0]*N for _ in ls]
moves={(t,u):step(T[t],T[u]) for t in range(18) for u in range(18)}
for s in range(N):
    ds=digits(s)
    for l,(i,j) in enumerate(ls):
        t,u=ds[i],ds[j]
        go[l][s]=sum(1<<(s+(v-t)*pw[i]+(w-u)*pw[j]) for v,w in moves[t,u])
def advance(S,l):
    out=0
    while S:
        b=S&-S;S-=b;out |= go[l][b.bit_length()-1]
    return out
def low(m,flags):
    return sum(T.index((m>>i&1,1^(m>>i&1),flags>>i&1))*pw[i] for i in range(3))

roots=(1<<low(1,7),1<<low(2,7))
reach={"":roots}
# Encode a projected end requirement by 8*m+f: end-port colours m,
# and the right cap tolerates D in the subset f of left neighbourhoods.
low_accept=[[sum(1<<low(m,h) for h in range(8) if not h&~f)
             for f in range(8)] for m in range(8)]
rels={}
for w in sorted(words,key=len):
    assert w[:-1] in reach
    v=tuple(advance(s,int(w[-1])) for s in reach[w[:-1]])
    reach[w]=v
    rels[w]=tuple(sum(1<<(8*m+f) for m in range(8) for f in range(8)
                      if low_accept[m][f]&s) for s in v)

ps=list(permutations(range(3)))
def p3(s,p):return sum(((s>>i)&1)<<p[i] for i in range(3))
def permrow(x,p):
    y=0
    while x:
        b=x&-x;x-=b;k=b.bit_length()-1
        y|=1<<(8*p3(k//8,p)+p3(k%8,p))
    return y
def orbit(v):
    return {q for p in ps for t in [tuple(permrow(x,p) for x in v)]
            for q in (t,t[::-1])}
keys={}
for w,v in rels.items():
    k=min(orbit(v))
    if k not in keys or (len(w),w)<(len(keys[k]),keys[k]):keys[k]=w
basis=[]
for k,w in sorted(keys.items(),key=lambda z:sum(x.bit_count() for x in z[0])):
    o=orbit(k)
    if not any(all((x&y)==x for x,y in zip(u,t)) for u,_ in basis for t in o):
        basis.append((k,w))
print("334 reachable witnesses ->",len(keys),"distinct low-output relation orbits ->",len(basis),"minimal")
print("Conservative universal relation bases (hex rows; original word):")
for (a,b),w in basis:print(f"{a:016x} {b:016x} {w}")
allrels=sorted(set(o for k,w in basis for o in orbit(k)))
print("All oriented obligations for first letter 01:",len(allrels))
print("Rows may be swapped because the left active indices 0,1 can be interchanged;",
      "the output indices can be permuted independently.")
print("Nonzero row-count distribution:",Counter(sum(bool(r) for r in v) for v in allrels))
print("Zero flags on all three final closed neighbourhoods possible for both input rows:",
      sum(all(r&0x0101010101010101 for r in v) for v in allrels),"/",len(allrels))
print("sha256 of sorted oriented obligations:",
      hashlib.sha256(b''.join(x.to_bytes(8,'little') for t in allrels for x in t)).hexdigest())
```
