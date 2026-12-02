```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Seek a smaller realization of the same obstruction. Keep the 15-cycle
# center; allow the three blocking leaves to have even factor cycles rather
# than paying for a separate diamond at each mismatched chord.
def gaps(w):
    n = len(w)
    return [(i,(i+1)%n,c) for i in range(n) for c in range(4)
            if all(w[(i+j)%n] != c for j in (-1,0,1,2))]

@lru_cache(None)
def oddwords(n):
    k = (n-3)//4
    A = {0} | set(range(3,n,4))
    shifts = [set((x+t)%n for x in A) for t in range(n)]
    seen = set()
    out = []
    for B,C in combinations(shifts,2):
        if A&B or A&C or B&C: continue
        w = tuple(0 if i in A else 1 if i in B else 2 if i in C else 3
                  for i in range(n))
        if any(w[i]==w[i-1] for i in range(n)): continue
        forms = []
        for v in (w,w[::-1]):
            for j in range(n):
                u = v[j:]+v[:j]
                rename = {3:3}
                for c in u:
                    if c not in rename: rename[c] = len(rename)-1
                forms.append(tuple(rename[c] for c in u))
        key = min(forms)
        if key in seen: continue
        seen.add(key)
        opts = gaps(w)
        if not opts or any(c!=3 for a,b,c in opts): continue
        for u,v in combinations(range(n),2):
            if (v-u) in (1,n-1) or w[u]==w[v]: continue
            if all(u in (a,b) or v in (a,b) for a,b,c in opts):
                out.append((w,u,v))
    return out

@lru_cache(None)
def evenwords(n):
    seen = set()
    def rec(w):
        if len(w)==n:
            if w[-1]==w[0]: return
            seen.add(min(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(n)))
        else:
            for c in range(4):
                if not w or w[-1]!=c: rec(w+(c,))
    rec(())
    return sorted(seen)

@lru_cache(None)
def pairings(v):
    if not v: return ((),)
    return tuple(((v[0],v[j]),)+p for j in range(1,len(v))
                 for p in pairings(v[1:j]+v[j+1:]))

def partitions(n,lo=4):
    if n==0: yield ()
    for x in range(lo,n+1,2):
        for p in partitions(n-x,x): yield (x,)+p

def connected(A):
    seen = q = 1
    while q:
        b = q & -q
        q ^= b
        t = A[b.bit_length()-1] & ~seen
        q |= t
        seen |= t
    return seen==(1<<len(A))-1

def factor_test(A, enumerate_all=False):
    full = (1<<len(A))-1
    hist = Counter()
    def dfs(rest):
        if not rest:
            unseen = full
            odd = 0
            while unseen:
                q = unseen & -unseen
                k = 0
                while q:
                    b = q & -q
                    q ^= b
                    unseen ^= b
                    k += 1
                    q |= A[b.bit_length()-1] & unseen
                odd += k%2
                if odd and not enumerate_all: return False
            hist[odd] += 1
            return not enumerate_all
        a = rest & -rest
        i = a.bit_length()-1
        ns = A[i] & rest
        while ns:
            b = ns & -ns
            ns ^= b
            j = b.bit_length()-1
            A[i] ^= b
            A[j] ^= a
            ok = dfs(rest ^ a ^ b)
            A[i] |= b
            A[j] |= a
            if ok: return True
        return False
    ans = dfs(full)
    return hist if enumerate_all else ans

start = monotonic()
def search():
    for m in range(7,18,2):
        tests = 0
        for n in range(7,m+1,4):
            for lengths in partitions(m-n):
                cycles = []
                base = [0]*(m+1)
                pos = 0
                for l in (n,)+lengths:
                    cyc = tuple(range(pos,pos+l))
                    cycles.append(cyc)
                    for i,x in enumerate(cyc):
                        base[x] = (1<<cyc[i-1]) | (1<<cyc[(i+1)%l])
                    pos += l
                for first,u,v in oddwords(n):
                    for extra in product(*(evenwords(l) for l in lengths)):
                        letters = first + sum(extra,())
                        free = tuple(i for i in range(m) if i not in (u,v))
                        gr = [tuple(i for i in free if letters[i]==c) for c in range(4)]
                        odds = [c for c,g in enumerate(gr) if len(g)%2]
                        if len(odds)!=1: continue
                        for z in gr[odds[0]]:
                            parts = [pairings(tuple(i for i in g if i!=z)) for g in gr]
                            for ms in product(*parts):
                                chords = sum(ms,())
                                A = base[:]
                                for x,y in chords+((u,m),(v,m),(z,m)):
                                    A[x] |= 1<<y
                                    A[y] |= 1<<x
                                if not connected(A): continue
                                tests += 1
                                if tests%1024==0 and monotonic()-start>215:
                                    print("time budget at leaf order",m,"connected closures tested",tests,flush=True)
                                    return
                                if not factor_test(A):
                                    print("SMALLER ROBUST LEAF: order",m,"cycles",cycles,
                                          "words",(first,)+extra,"ports (cover first)",(u,v,z),
                                          "chords",chords,"gap options",gaps(first),
                                          "closure 2-factor histogram",dict(factor_test(A,True)),
                                          "connected closures tested at this order",tests,flush=True)
                                    return
        print("completed leaf order",m,"connected closures tested",tests,flush=True)
search()
```
