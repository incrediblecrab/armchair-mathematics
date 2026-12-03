```python
import os, tempfile, time, json
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="crt33-"))
source = r'''
from itertools import permutations
from functools import reduce
from operator import or_
from random import Random

M = (1 << 33) - 1
def rot(x, t):
    return ((x << t) & M) | (x >> (33-t))

G = [tuple((a*i+d) % 11 for i in range(11))
     for a in range(1,11) for d in range(11)]

def burnside():
    sums = [0]*34
    for g in G:
        left = set(range(11))
        lens = []
        while left:
            i = min(left)
            L = 0
            while i in left:
                left.remove(i)
                L += 1
                i = g[i]
            lens.append(L)
        for h in permutations(range(3)):
            for one, two, sign in [(1,1,1),(0,1,-1),(1,0,-1),(0,0,1)]:
                p = [1]
                for L in lens:
                    f = list(range(3))
                    for _ in range(L):
                        f = [h[j] for j in f]
                    fixed = sum(i==j for i,j in enumerate(f))
                    q = [0]*(len(p)+3*L)
                    for j,v in enumerate((1,one*fixed,two*fixed,1)):
                        for k,c in enumerate(p):
                            q[k+j*L] += v*c
                    p = q
                for b,c in enumerate(p):
                    sums[b] += sign*c
    assert all(x%660 == 0 for x in sums)
    return [x//660 for x in sums]

def shapes(b, n=11):
    if n==0:
        if b==0:
            yield ()
        return
    for j in range(max(0,b-3*(n-1)),min(3,b)+1):
        for tail in shapes(b-j,n-1):
            yield (j,)+tail

def labels(p, m=-1):
    if not p:
        yield ()
        return
    for c in range(min(m+1,2)+1):
        for tail in labels(p-1,max(m,c)):
            yield (c,)+tail

def normalize(t):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in t)

def classes(b):
    seen = set()
    for sh in shapes(b):
        if 1 not in sh or 2 not in sh or sh in seen:
            continue
        P = [i for i in range(11) if sh[i] in (1,2)]
        stab = []
        for g in G:
            v = tuple(sh[i] for i in g)
            seen.add(v)
            if v==sh:
                stab.append(tuple(P.index(g[i]) for i in P))
        used = set()
        for lab in labels(len(P)):
            if lab in used:
                continue
            used.update(normalize(tuple(lab[i] for i in g)) for g in stab)
            f = [7 if j==3 else 0 for j in sh]
            for i,c in zip(P,lab):
                f[i] = (1<<c) ^ (7 if sh[i]==2 else 0)
            yield sum(1<<x for x in range(33) if f[x%11] & (1<<(x%3)))

def rank(rows):
    piv = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
    return len(piv)

def verify(B, gens, s):
    b = B.bit_count()
    assert len(gens)==rank(gens)==b+s
    assert rank(gens + [rot(x,11) for x in gens])==b+s
    D = set()
    for t in range(11):
        A = rot(B,3*t)
        piv = {}
        K = [0]
        for x in gens:
            while x&A:
                k = (x&A).bit_length()
                if k not in piv:
                    piv[k] = x
                    break
                x ^= piv[k]
            else:
                K += [v^x for v in K]
        if len(K) != 1<<s:
            return None
        for x in K[1:]:
            D.update((x,rot(x,11),rot(x,22)))
    if s==0:
        assert not D
        return (0,0,0)
    vs = sorted(D)
    nbr = [{y for y in vs[i+1:] if (x^y) in D} for i,x in enumerate(vs)]
    adj = dict(zip(vs,nbr))
    edges = sum(map(len,nbr))
    if s==1:
        return None if edges else (len(D),0,0)
    assert s==2
    triangles = 0
    for x in vs:
        for y in adj[x]:
            common = adj[x] & adj[y]
            if any(adj[z] & common for z in common):
                return None
            triangles += len(common)
    return (len(D),edges,triangles)

ALL = (1<<2048)-1
odd = [0]
for k in range(11):
    m = sum(1<<q for q in range(2048) if q & (1<<k))
    odd += [v^m for v in odd]

def choose_U(spaces, u, rng):
    if not u:
        return []
    valid = ALL
    for T in spaces:
        valid &= reduce(or_,(odd[x] for x in T))
        if not valid:
            return None
    if u==1:
        return [(valid & -valid).bit_length()-1]
    for _ in range(5 if u==2 else 2):
        if not valid:
            break
        v = (valid >> rng.randrange(2048))
        # Sample a cyclic starting position, not a random 2048-bit vector.
        offset = rng.randrange(2048)
        tail = valid >> offset
        q = (offset+(tail & -tail).bit_length()-1 if tail
             else (valid & -valid).bit_length()-1)
        valid ^= 1<<q
        sub = []
        for T in spaces:
            pivot = next(x for x in T if (q&x).bit_count()%2)
            sub.append([x^pivot if (q&x).bit_count()%2 else x
                        for x in T if x!=pivot])
        rest = choose_U(sub,u-1,rng)
        if rest is not None:
            return [q]+rest
    return None

def f4rot(x,w):
    lo = ((1<<(2*w))-1)//3
    a, b = x&lo,(x>>1)&lo
    return b | ((a^b)<<1)

def pack(U, phase, w):
    gens = [sum(1<<x for x in range(33) if q>>(x%11)&1) for q in U]
    gens += [sum(1<<x for x in range(33) if phase[x%11][x%3]>>k&1)
             for k in range(2*w)]
    return gens

def simultaneous(B, tries):
    rng = Random(B)
    pts = [(x%11,x%3) for x in range(33) if B>>x&1]
    counts = [sum(i==j for i,h in pts) for j in range(11)]
    b = len(pts)
    splits = [w for w in range(1,b//2+1)
              if counts.count(3)<=b-2*w<=11-counts.count(0)
              and 2*w>=counts.count(2)+2*counts.count(3)]
    for it in range(tries):
        w = splits[it%len(splits)]
        u = b-2*w
        p = [rng.randrange(int(it%4!=3),1<<(2*w)) for _ in range(11)]
        if it==0 and w==1:
            p = [1]*11
        phase = [(v,f4rot(v,w),v^f4rot(v,w)) for v in p]
        spaces = []
        for t in range(11):
            piv = {}
            dep = []
            for j,h in pts:
                i = (j+t)%11
                x,y = phase[i][h],1<<i
                while x:
                    k = x.bit_length()
                    if k not in piv:
                        piv[k] = x,y
                        break
                    a,c = piv[k]
                    x,y = x^a,y^c
                else:
                    dep.append(y)
            if len(dep)!=u or rank(dep)!=u:
                break
            spaces.append(dep)
        else:
            U = choose_U(spaces,u,rng)
            if U is not None:
                gens = pack(U,phase,w)
                assert verify(B,gens,0)==(0,0,0)
                return gens
    return None
'''
(work/"engine.py").write_text(source)
exec(source)
start = time.monotonic()
tot = burnside()
print("WORK",str(work),flush=True)
print("Mixed affine orbit counts from Burnside, (b,count):",
      [(b,tot[b]) for b in range(4,24)],flush=True)
with (work/"s0.jsonl").open("w") as out, (work/"pending.jsonl").open("w") as pending:
    for b in range(4,10):
        done = hits = 0
        first = firstmiss = None
        for B in classes(b):
            if time.monotonic()-start > 235:
                break
            gens = simultaneous(B,36 if b<=6 else 12)
            done += 1
            if gens is None:
                print(json.dumps(B),file=pending)
                if firstmiss is None:
                    firstmiss = B
            else:
                hits += 1
                print(json.dumps([B,gens]),file=out)
                if first is None:
                    first = [B,gens]
        else:
            assert done==tot[b], (done,tot[b])
        out.flush()
        pending.flush()
        print("b,total,processed,s0,pending,first_cert,first_pending:",
              b,tot[b],done,hits,done-hits,first,firstmiss,flush=True)
        if done!=tot[b]:
            break
```
