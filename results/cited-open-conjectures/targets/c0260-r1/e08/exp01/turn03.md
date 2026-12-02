```python
from itertools import combinations, product
from collections import Counter

# Target a star: three leaf 3-poles and one central odd cycle. If closing
# each leaf with a new vertex gives a non-3-edge-colorable cubic graph,
# every 2-factor of the assembled graph has an odd cycle inside EACH leaf.
# Indeed, it either stays inside the odd-order leaf, or uses two cut edges;
# in the latter case an internally all-even remainder would close to an
# all-even 2-factor. Three forced odd cycles imply at least four by parity.

def words(n):
    k = (n-3)//4
    # Seek exactly three eligible gaps, all missing color 3. Each of 0,1,2
    # occurs k+1 times, with one cyclic spacing 3 and all others 4.
    A = {0} | set(range(3,n,4))
    assert len(A)==k+1
    shifts = [frozenset((i+t)%n for i in A) for t in range(n)]
    seen = set()
    for B,C in combinations(shifts,2):
        if A&B or A&C or B&C:
            continue
        w = tuple(0 if i in A else 1 if i in B else 2 if i in C else 3
                  for i in range(n))
        if any(w[i]==w[(i+1)%n] for i in range(n)):
            continue
        forms = []
        for v in (w,w[::-1]):
            for i in range(n):
                u = v[i:]+v[:i]
                rename = {3:3}
                for c in u:
                    if c not in rename:
                        rename[c] = len(rename)-1
                forms.append(tuple(rename[c] for c in u))
        key = min(forms)
        if key in seen:
            continue
        seen.add(key)
        gaps = []
        for i in range(n):
            miss = set(range(4))-{w[(i+j)%n] for j in (-1,0,1,2)}
            if miss:
                gaps.extend((i,(i+1)%n,c) for c in sorted(miss))
        if len(gaps)==3 and all(c==3 for a,b,c in gaps):
            yield w, tuple((a,b) for a,b,c in gaps)

def matchings(vs):
    if not vs:
        yield ()
    elif len(vs)%2==0:
        a = vs[0]
        for j in range(1,len(vs)):
            for rem in matchings(vs[1:j]+vs[j+1:]):
                yield ((a,vs[j]),)+rem

def even_factor(n,edges):
    adj = [0]*n
    for a,b in edges:
        adj[a] |= 1<<b
        adj[b] |= 1<<a
    assert all(x.bit_count()==3 for x in adj)
    full = (1<<n)-1
    def dfs(rest):
        if not rest:
            unseen = full
            while unseen:
                a = unseen & -unseen
                q = a
                size = 0
                while q:
                    bit = q & -q
                    q ^= bit
                    if not bit & unseen:
                        continue
                    unseen ^= bit
                    size += 1
                    q |= adj[bit.bit_length()-1] & unseen
                if size%2:
                    return False
            return True
        a = rest & -rest
        i = a.bit_length()-1
        ns = adj[i] & rest
        while ns:
            b = ns & -ns
            ns ^= b
            j = b.bit_length()-1
            adj[i] ^= b
            adj[j] ^= a
            ok = dfs(rest ^ a ^ b)
            adj[i] |= b
            adj[j] |= a
            if ok:
                return True
        return False
    return dfs(full)

for n in (7,11,15,19):
    tally = Counter()
    found = None
    center = None
    for w,gaps in words(n):
        tally['words'] += 1
        if len(set(sum(gaps,())))==6 and center is None:
            center = (w,gaps)
        if found is not None:
            continue
        for u,v in combinations(range(n),2):
            if w[u]==w[v] or not all(u in e or v in e for e in gaps):
                continue
            for z in range(n):
                if z in (u,v):
                    continue
                ports = (u,v,z)
                groups = [tuple(i for i in range(n) if w[i]==c and i not in ports)
                          for c in range(4)]
                if any(len(g)%2 for g in groups):
                    continue
                for ms in product(*(matchings(g) for g in groups)):
                    chords = sum(ms,())
                    edges = [(i,(i+1)%n) for i in range(n)]
                    edges += list(chords)+[(p,n) for p in ports]
                    tally['closed graphs tested'] += 1
                    if not even_factor(n+1,edges):
                        found = (w,gaps,ports,chords)
                        break
                if found: break
            if found: break
    print("order",n,dict(tally),"first robust leaf (cover ports first):",found,
          "first disjoint-gap center:",center,flush=True)
```
