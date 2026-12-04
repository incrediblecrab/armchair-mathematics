```python
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb
from collections import Counter

def m(s): return sum(1 << (int(c)-1) for c in s)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
def sub(x,y): return x&y==x
E=255
pts=[1<<i for i in range(8)]
pairs=[17<<i for i in range(4)]
NB={x|y for x,y in combinations(pairs,2)}-{m('1357')}
def rank(x): return min(4,x.bit_count())-int(x in NB)
R={x:rank(x) for x in range(256) if all(rank(x|p)>rank(x) for p in pts if not x&p)}
L=[x for x in R if R[x]==2]
H=[x for x in R if R[x]==3]
over={l:tuple(f for f in H if sub(l,f)) for l in L}
inside={f:tuple(l for l in L if sub(l,f)) for f in H}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        q=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(q[i] for i in range(8) if x>>i&1) for x in range(256)))

def packing(u,g,h,rows):
    opts=[(f^u,h[f]) for f in rows if h[f] and sub(u,f) and sub(f,g) and f not in (u,g)]
    @lru_cache(None)
    def best(rem):
        return max((t+best(rem^s) for s,t in opts if sub(s,rem)),default=0)
    return best(g^u)

def run(T,four):
    group=[q for q in autos if q[T]==T and {q[l] for l in four}==four]
    ext=[l for l in L if not sub(l,T)]
    hh=[f for f in H if f!=T]
    base={f:4*int((f&T) in four) for f in hh}
    meet={l:sum(base[f] for f in over[l]) for l in ext}
    cand=[]
    def compatible(x,y):
        if not (x&T or y&T or x&y): return False
        forced=set(over[x])|set(over[y])
        if any(sum(f in forced for f in over[s] if f!=T)>1 for s in inside[T]): return False
        for f in set(over[x])&set(over[y]):
            if base[f]+2<4: return False
        return True
    adj={l:{k for k in ext if k>l and compatible(l,k)} for l in ext}
    def cliques(chosen,avail):
        if tuple(chosen)==min(tuple(sorted(q[l] for l in chosen)) for q in group):
            cand.append(tuple(chosen))
        for l in sorted(avail):
            cliques(chosen+[l],avail&adj[l])
    cliques([],set(ext))

    ans=set()
    for marks in cand:
        forced=set().union(*(over[l] for l in marks))
        b={l:4 if l in four else 2 if l in marks else 0 for l in L}
        choices=[(None,)+tuple(f for f in over[s] if f!=T)
                 for s in sorted(four) if not forced.intersection(over[s])]
        V0=728-6*sum(b[s]**2 for s in inside[T])+sum(
            8*(len(over[l])-1)-12*(10-meet[l]) for l in marks)
        P0=45-sum(comb(b[s],2) for s in inside[T])+sum(meet[l]-9 for l in marks)
        def admissible(sel):
            c={f:(10 if f==T else base[f]+2*(f in sel)) for f in H}
            h={**b,**c}
            for l in L:
                if sum(c[f] for f in over[l])>12+(len(over[l])-1)*b[l]: return False
            for f in H:
                if any(sum(b[l] for l in inside[f] if l&p)>c[f] for p in pts if f&p): return False
                if any(b[l]+b[k]>c[f] for l,k in combinations(inside[f],2) if not l&k): return False
            return all(packing(u,E,h,L+H)<=12 for u in [0]+pts)
        def record(sel,v,p):
            c={f:(10 if f==T else base[f]+2*(f in sel)) for f in H}
            vv,pp=12**3-sum(t**3 for t in c.values()),comb(11,3)-sum(comb(t,3) for t in c.values())
            for l in L:
                t=b[l]; k=len(over[l]); d=12+(k-1)*t-sum(c[f] for f in over[l])
                vv+=(k-1)*t**3-3*d*t*t
                pp+=(1-d)*comb(t,2)+(k-1)*comb(t,3)
            assert (vv,pp)==(v,p)
            key=min((tuple(sorted(q[l] for l in marks)),tuple(sorted(q[f] for f in sel-forced)))
                    for q in group)
            ans.add((key,v,p))
        for pick in product(*choices):
            sel=forced|{f for f in pick if f is not None}
            v=V0-sum(8+12*base[f] for f in sel)
            p=P0-sum(base[f] for f in sel)
            if v<=0 or p>=0 or not admissible(sel): continue
            # Every remaining even increment has zero base and costs exactly 8 volume.
            def extras(sel,rem,v):
                record(sel,v,p)
                if v<=8: return
                for j,f in enumerate(rem):
                    ss=sel|{f}
                    if admissible(ss): extras(ss,rem[j+1:],v-8)
            extras(sel,[f for f in hh if f not in sel and not base[f]],v)
    print("template",lab(T),tuple(map(lab,sorted(four))),"exterior cores",len(cand),
          "orbits by (V,P)",dict(Counter((v,p) for _,v,p in ans)),flush=True)
    for ((marks,additional),v,p) in sorted(ans):
        print("  exterior 2-lines",tuple(map(lab,marks)),"extra +2 planes",
              tuple(map(lab,additional)),"(V,P)",(v,p),flush=True)

seen=set()
for T in sorted(NB):
    for four0 in combinations(inside[T],4):
        four=set(four0)
        if any(sum(bool(p&l) for l in four)!=2 for p in pts if p&T): continue
        key=min((q[T],tuple(sorted(q[l] for l in four))) for q in autos)
        if key in seen: continue
        seen.add(key)
        run(T,four)
```
