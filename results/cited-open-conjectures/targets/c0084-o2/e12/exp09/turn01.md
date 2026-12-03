```python
from collections import Counter
from functools import lru_cache

class Ball:
    def __init__(self, A, L):
        self.L = L
        r = len(A)
        v = (1,) * r
        orbit, ids = [v], {v: 0}
        self.word, self.n, self.R = [""], [0], []
        for u, v in enumerate(orbit):
            row = []
            for s in range(r):
                # v = w^{-1} rho in simple-coroot coordinates, rho_i = 1.
                if self.n[u] == L and v[s] > 0:
                    row.append(-1)
                    continue
                h = tuple(v[i] - A[i][s]*v[s] for i in range(r))
                j = ids.get(h)
                if j is None:
                    assert v[s] > 0
                    j = ids[h] = len(orbit)
                    orbit.append(h)
                    self.n.append(self.n[u]+1)
                    self.word.append(self.word[u]+chr(97+s))
                row.append(j)
            self.R.append(row)
        del orbit, ids
        N = len(self.n)
        self.down, self.cov, self.proper = [()], [()], [0]
        self.up = [[] for _ in range(N)]
        for u in range(1, N):
            s = ord(self.word[u][-1])-97
            v = self.R[u][s]
            # Delete each single letter, retaining even nonreduced products.
            d = (v,) + tuple(self.R[h][s] for h in self.down[v])
            assert len(set(d)) == self.n[u] and min(d) >= 0
            c = tuple(h for h in d if self.n[h]+1 == self.n[u])
            I = 0
            for h in c:
                I |= self.proper[h] | (1 << h)
            self.proper.append(I)
            self.down.append(d)
            self.cov.append(c)
            for h in d:
                self.up[h].append(u)
        self.um = lru_cache(maxsize=2048)(
            lambda u: sum(1 << v for v in self.up[u]))
    def val(self, word):
        u = 0
        for s in word:
            u = self.R[u][ord(s)-97]
            assert u >= 0
        return u
    def ideal(self, w):
        return self.proper[w] | (1 << w)
    def deg(self, I, u):
        return self.n[u]+(I & self.um(u)).bit_count()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def finite_coset(B, g, p, r):
    levels = [{B.val(g)}]
    for k in range(1, 5):
        levels.append({B.val("".join((p,r)[(s+i)%2] for i in range(k))+g)
                       for s in range(2)})
    assert list(map(len, levels)) == [1,2,2,2,1]
    M = set.union(*levels)
    assert len(M) == 8
    return levels, M

def observe(B, w, I, y, M, S, records, designated=None):
    S["endpoints"] += 1
    L = B.n[w]
    if B.deg(I,y) != L:
        return
    S["zero_y"] += 1
    if not any(z in M and B.deg(I,z)>L for z in bits(I & B.um(y))):
        return
    S["zero_y_positive_slice_neighbor"] += 1
    z = next(z for z in bits(I & B.um(y)) if z in M and B.deg(I,z)>L)
    for x in B.cov[y]:
        if x in M:
            continue
        S["outside_cover_triples"] += 1
        if B.deg(I,x) != L:
            continue
        hits = [(u,B.deg(I,u)) for u in bits(I & B.um(x))]
        assert all(d >= L for _,d in hits)
        h = sum(d > L for _,d in hits)
        S["zero_outside_cover_triples"] += 1
        S["detectors="+str(h)] += 1
        if x == designated:
            S["designated_zero_cover_triples"] += 1
            S["designated_detectors="+str(h)] += 1
        key = (h,L,B.word[w],B.word[x])
        if "best" not in records or key < records["best"][0]:
            records["best"] = (key, dict(w=B.word[w],x=B.word[x],y=B.word[y],
                z=B.word[z], interval=I.bit_count(), length=L,
                degrees=[B.deg(I,v) for v in (x,y,z)],
                upward=[(B.word[u],d) for u,d in hits]))

def first():
    B = Ball([[2,-1,-1],[-1,2,-1],[-2,-2,2]],18)
    C = {k:Counter() for k in (2,3)}
    rec = {k:{} for k in C}
    configs = []
    for g,word in enumerate(B.word):
        if B.n[g]>6:
            break
        levels,M = finite_coset(B,word,"aba","aca")
        if any(B.n[v]<=B.n[g] for v in M-{g}):
            continue
        for k in C:
            req = sum(1<<v for v in levels[k])
            ban = sum(1<<v for v in levels[k+1])
            configs.append((k,req,ban,levels[k-2],M))
            C[k]["coset_minima"] += 1
    mask = (1 << max(max(a.bit_length(),b.bit_length()) for _,a,b,_,_ in configs))-1
    for w in range(len(B.n)):
        I = B.ideal(w)
        small = I & mask
        for k,req,ban,ys,M in configs:
            if small & req != req or small & ban:
                continue
            C[k]["two_maximum_slices"] += 1
            for y in ys:
                observe(B,w,I,y,M,C[k],rec[k])
    print("(3,4,4) ball",len(B.n),flush=True)
    for k in C:
        print("k",k,dict(C[k]),rec[k],flush=True)

def adjacent():
    B = Ball([[2,-1,0,0],[-1,2,-1,-1],[0,-2,2,0],[0,-3,0,2]],14)
    seed = "bcabcabd"
    x,y = B.val("bcb"), B.val("bcbd")
    levels,M = finite_coset(B,"bcbd","bab","c")
    assert x in B.cov[y] and x not in M
    match = [0]*len(B.n)
    C, rec, realized = Counter(), {}, Counter()
    for w in range(1,len(B.n)):
        # Maximum seed-prefix matched among ALL reduced words for w.
        m = 0
        for s,v in enumerate(B.R[w]):
            if v<0 or B.n[v]>=B.n[w]:
                continue
            j = match[v]
            m = max(m, j+int(j<len(seed) and seed[j]==chr(97+s)))
        match[w] = m
        if m != len(seed):
            continue
        I = B.ideal(w)
        C["insertion_tops"] += 1
        k = max(i for i,lev in enumerate(levels) if all((I>>u)&1 for u in lev))
        if k in (1,2,3) and not any((I>>u)&1 for u in levels[k+1]):
            realized[k] += 1
        observe(B,w,I,y,M,C,rec,designated=x)
        if B.deg(I,x)==B.n[w]:
            C["all_tops_designated_x_zero"] += 1
            if not any(B.deg(I,u)>B.n[w] for u in bits(I & B.um(x))):
                C["all_tops_designated_x_undetected"] += 1
                xb = 1 << x
                for z in bits(I):
                    if (z==x or B.proper[z]&xb) and B.deg(I,z)>B.n[w]:
                        print("CANDIDATE",B.word[x],B.word[z],B.word[w],
                              "degrees",B.deg(I,x),B.deg(I,z),
                              [(B.word[u],B.deg(I,u)) for u in bits(I & B.um(x))],
                              flush=True)
                        break
    print("B3+d ball",len(B.n),"two-maximum tops by k",dict(realized),
          dict(C),rec,flush=True)

first()
adjacent()
```
