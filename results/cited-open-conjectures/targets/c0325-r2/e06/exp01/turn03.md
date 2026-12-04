```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import base64, json, zlib
import numpy as np

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def parts(n, bound):
    if n == 0:
        yield ()
    for k in range(min(n,bound), 0, -1):
        for tail in parts(n-k,k):
            yield (k,) + tail

@lru_cache(None)
def sym(n, par):
    out = []
    for p in permutations(range(n)):
        if {sum(1<<p[i] for i in bits(g)) for g in par} != set(par):
            continue
        T = [0]*(1<<n)
        for g in range(1,1<<n):
            u = g & -g
            T[g] = T[g^u] | (1 << p[u.bit_length()-1])
        out.append((p,T))
    return out

@lru_cache(None)
def mel_arrays(n):
    S = np.arange(1<<n, dtype=np.int16)
    pc = np.array([s.bit_count() for s in range(1<<n)], dtype=np.int16)
    loss = np.array([0 if j<3 else j*(j-1)//2+j-3 for j in range(n+1)],dtype=np.int16)
    return S, pc, pc*(pc-1)//2-3, loss

@lru_cache(maxsize=2048)
def penalty(n,g):
    S,pc,_,loss = mel_arrays(n)
    return loss[pc[S&g]], (S&g)!=S

def obstruction(n, points):
    _,pc,budget,_ = mel_arrays(n)
    left = budget.copy()
    proper = pc>=3
    for g in points:
        if g.bit_count()>2:
            v,w = penalty(n,g)
            left -= v
            proper &= w
    bad = np.flatnonzero(proper & (left<0))
    return int(bad[np.argmin(pc[bad])]) if len(bad) else 0

def profiles(n, other):
    E = (1<<n)-1
    edges = [sum(1<<i for i in ij) for ij in combinations(range(n),2)]
    edge = [sum(1<<j for j,q in enumerate(edges) if g&q==q) for g in range(E+1)]
    out = []
    for sizes in parts(n,n):
        pos, par = 0, []
        for k in sizes:
            par.append(((1<<k)-1)<<pos)
            pos += k
        par = tuple(sorted(par))
        rem = ((1<<len(edges))-1) ^ sum(edge[g] for g in par)
        usable = [g for g in range(E+1) if edge[g] and not edge[g]&~rem]
        choices = [[g for g in usable if g&q==q] for q in edges]
        seen = set()
        def visit(r,groups,deg):
            if not r:
                if len(groups)<other or tuple(sorted(groups)) in seen:
                    return
                orbit = {tuple(sorted(T[g] for g in groups)) for _,T in sym(n,par)}
                seen.update(orbit)
                gs = min(orbit)
                if not obstruction(n+1, gs+tuple(g|(1<<n) for g in par)):
                    out.append((par,gs))
                return
            j = (r&-r).bit_length()-1
            for g in choices[j]:
                if edge[g]&~r or any(deg[i]>=other-2 for i in bits(g)):
                    continue
                for i in bits(g): deg[i]+=1
                visit(r^edge[g],groups+(g,),deg)
                for i in bits(g): deg[i]-=1
        visit(rem,(),[0]*n)
    return out

@lru_cache(None)
def pack(sizes,bins):
    if len(sizes)<sum(need for cap,need in bins) or sum(sizes)>sum(cap for cap,need in bins):
        return False
    if not sizes:
        return True
    k = sizes[0]
    return any(pack(sizes[1:],tuple(sorted(bins[:i]+bins[i+1:]+((cap-k,False),))))
               for i,(cap,need) in enumerate(bins)
               if cap>=k and (not i or bins[i-1]!=bins[i]))

def fits(G,H,n,other):
    sizes = tuple(sorted((g.bit_count() for g in G),reverse=True))
    bins = tuple(sorted((other-sum(g>>i&1 for g in H),True) for i in range(n)))
    return pack(sizes,bins)

@lru_cache(None)
def autos(n, par, groups):
    ans = []
    for p,T in sym(n,par):
        dest = tuple(T[g] for g in groups)
        if set(dest)==set(groups):
            ans.append((p,tuple(dest.index(x) for x in groups)))
    return ans

def act(t,inv,p):
    return tuple(p[t[j]] for j in inv)

def assign(groups,avail,cap):
    n = len(avail)
    order = sorted(range(len(groups)),key=lambda j:-groups[j].bit_count())
    t = [-1]*len(groups)
    def rec(k,missing):
        if missing.bit_count()>len(order)-k:
            return
        if k==len(order):
            yield tuple(t)
            return
        j = order[k]; g = groups[j]; sz = g.bit_count()
        for h in range(n):
            if avail[h]&g != g or cap[h]<sz:
                continue
            t[j]=h; avail[h]^=g; cap[h]-=sz
            yield from rec(k+1,missing&~(1<<h))
            avail[h]^=g; cap[h]+=sz
    yield from rec(0,(1<<n)-1)

R,B = profiles(5,6),profiles(6,5)
pairs = [(i,j) for i,(_,rg) in enumerate(R) for j,(_,bg) in enumerate(B)
         if fits(rg,bg,6,5) and fits(bg,rg,5,6)]
assert (len(R),len(B),len(pairs))==(10,11,21)
print("Rebuilt profiles and capacity-compatible pairs:",len(R),len(B),len(pairs), flush=True)

allpairs = [sum(1<<i for i in ij) for ij in combinations(range(12),2)]
counts,killed,byprofile = Counter(),Counter(),Counter()
survivors = []
example = None
for ri,bi in pairs:
    rp,rg = R[ri]; bp,bg = B[bi]
    ra,ba = autos(5,rp,rg),autos(6,bp,bg)
    ac = [5-sum(g>>i&1 for g in bg) for i in range(6)]
    seen = set()
    for a in assign(rg,[31]*6,ac.copy()):
        if a in seen: continue
        stab = []
        for pr,ir in ra:
            for pb,ib in ba:
                y = act(a,ir,pb); seen.add(y)
                if y==a: stab.append((pr,ib))
        counts["partial_orbits"]+=1
        avail = [63]*5
        for g,h in zip(rg,a):
            for i in bits(g): avail[i]&=~(1<<h)
        seen_b = set()
        for b in assign(bg,avail.copy(),[v.bit_count() for v in avail]):
            if b in seen_b: continue
            orb = {act(b,ib,pr) for pr,ib in stab}
            seen_b.update(orb)
            counts["complete_orbits"]+=1
            counts["assignments_at_fixed_profile_representatives"]+=len(ra)*len(ba)//len(stab)*len(orb)
            pts = [2048|g for g in rp]+[2048|(g<<5) for g in bp]
            pts += [g|(1<<(5+h)) for g,h in zip(rg,a)]
            pts += [(g<<5)|(1<<h) for g,h in zip(bg,b)]
            large = sorted(g for g in pts if g.bit_count()>=3)
            assert all(sum((g&q)==q for g in large)<=1 for q in allpairs)
            s = obstruction(12,large)
            if s:
                killed[s.bit_count()]+=1
                if example is None:
                    vertices = large+[q for q in allpairs if not any((g&q)==q for g in large)]
                    tv = Counter((g&s).bit_count() for g in vertices if (g&s).bit_count()>=2)
                    example = (large,s,sorted(tv.items()))
            else:
                byprofile[ri,bi]+=1
                survivors.append(large)

print("Incidence counts:",dict(counts))
print("Melchior exclusions by smallest obstructing subfamily size:",sorted(killed.items()))
print("Example (multiplicity>=3 masks, subfamily mask, restricted t-vector):",example)
print("Survivors:",len(survivors),"by profile:",sorted(byprofile.items()))
# Make the next run independent of the sandbox filesystem.
data = json.dumps(survivors,separators=(',',':')).encode()
encoded = base64.b85encode(zlib.compress(data,9)).decode()
if len(encoded)<=42000:
    print("Surviving incidence masks, zlib/base85 JSON:",encoded)
else:
    print("First 10 surviving incidence lists:",survivors[:10])
```
