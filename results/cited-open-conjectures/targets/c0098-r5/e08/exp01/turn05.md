```python
from itertools import combinations
from functools import cache
from collections import Counter
import base64, json, zlib

data = "c-pm<TMmRE3`IB858Lw4wGj8ejj;?0DuNM^Xh}ql7jBDl6F7$}oNfl+l3wh>46_Ua8Mu9oKwC#5hp0l-A({}8*8e;S5aLtjCO=sQYIo>otSVp`a1@sATrczz<;}r0(i*w?*jLCZ9;MeT8E(45QF&Lr$X39RmrOv<-ZD{i1AZ>xy|JG>)(5{7@eDW=uciuq<kBmw!K3L?+lk$62Rv2qeEN~@cz%uNw8(VA8<oX-zn5}er#at%*N^yOiS2`@DZlrzz7DE(j8|~wP}!l}q?fHMH@(erb<gq$-mV|f|M{N"
rows = json.loads(zlib.decompress(base64.b85decode(data)))
p = 31
F = set(range(p))
inv = {x: pow(x,-1,p) for x in range(1,p)}
sig = [((3,3),6), ((2,2,2),5), ((2,2,2,2),6), ((3,2,2,1),6),
       ((3,3,2,2),7), ((3,3,3,3),8), ((2,2,1,1),5), ((3,3,3),7)]

def implies(r,k,s):
    w,h = s
    return k<=h and len(r)>=len(w) and all(a>=b for a,b in zip(r,w))

def covers(row,s):
    return [j for j,(r,k) in enumerate(zip(row[1],row[2])) if implies(r,k,s)]

cover = next(sub for n in range(1,len(sig)+1) for sub in combinations(sig,n)
             if all(any(covers(row,s) for s in sub) for row in rows))
print("Smallest cover from the tested ray signatures:",cover)
for s in cover:
    print("signature -> (assignment,ray)",
          s,[(row[0],covers(row,s)[0]) for row in rows
             if s==next(w for w in cover if covers(row,w))])

def placements(need,I,used=()):
    if not need:
        yield used
        return
    n = need[0]
    for t,M in I.items():
        if any(t==u for u,_ in used) or (used and len(used[-1][1])==n and t<=used[-1][0]):
            continue
        for H in combinations(M,n):
            yield from placements(need[1:],I,used+((t,H),))

@cache
def marked(b):
    def translate(B,u):
        return tuple(sorted((v-u)%p for v in B))
    return tuple((0,)+tail for tail in combinations(range(1,p),b-1)
                 if all((0,)+tail<=translate((0,)+tail,u) for u in tail))

# Recheck the compressed certificate with sets and direct slope divisions,
# independently of the bit rotations and forward-pruning recursion of turn 4.
tests = dict.fromkeys((*cover,((2,2,1,1),5),((3,3,3),7)))
for r,k in tests:
    totals = Counter()
    by_axis = []
    for z in (2,3,4,5,6,12):
        A = (0,1,z)
        count = Counter()
        for B in marked(r[0]):
            D = {(b-a)%p for b in B for a in A}
            if len(D)>k:
                continue
            for extra in combinations(sorted(F-D),k-len(D)):
                C = D.union(extra)
                count["BC"] += 1
                I = {}
                for t in range(2,p):
                    H = tuple(h for h in range(p)
                              if all(((h-a)*inv[t])%p in C for a in A)
                              and all(((h-b)*inv[t-1])%p in C for b in B))
                    if H:
                        I[t] = H
                caps = sorted(map(len,I.values()),reverse=True)
                if len(caps)<len(r)-1 or any(n>v for n,v in zip(r[1:],caps)):
                    continue
                count["capacity"] += 1
                forbidden = []
                first = None
                for hs in placements(r[1:],I):
                    count["placements"] += 1
                    bad = {((y-x)*inv[(u-t)%p])%p
                           for (t,H),(u,K) in combinations(hs,2)
                           for x in H for y in K} - C
                    if not bad:
                        count["valid"] += 1
                    if first is None:
                        first = (hs,sorted(bad))
                    forbidden.append(bad)
                assert forbidden
                print("marked-capacity exception",r,k,"A",A,"B",B,"C",sorted(C),
                      "I",I,"placements",len(forbidden),
                      "slopes forced outside C in every placement",
                      sorted(set.intersection(*forbidden)),"first",first)
        totals.update(count)
        by_axis.append((z,count["BC"],count["capacity"],count["placements"],count["valid"]))
    print("certificate",r,k,"(axis third, BC, capacity, placements, valid)",by_axis,
          "totals",dict(totals),flush=True)
    assert totals["valid"]==0
```
