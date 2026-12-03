```python
from itertools import combinations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def components(g, m):
    while m:
        q = front = m & -m
        while front:
            u = (front & -front).bit_length()-1
            front &= front-1
            new = g[u] & m & ~q
            q |= new
            front |= new
        yield q
        m ^= q

def has_p6(g):
    def dfs(u, allowed, left):
        nb = g[u] & allowed
        if left == 1:
            return bool(nb)
        return any(dfs(w, allowed & ~g[u], left-1) for w in bits(nb))
    return any(dfs(u, ((1<<len(g))-1) ^ (1<<u), 5) for u in range(len(g)))

def joined(g, S, T):
    n = len(g)
    i,j,x,v = range(n,n+4)
    h = g[:] + [S | 1<<x, T | 1<<x, (1<<i)|(1<<j)|(1<<v), 1<<x]
    for u in bits(S): h[u] |= 1<<i
    for u in bits(T): h[u] |= 1<<j
    return h

def valid_mask(g, S):
    # Return all (Q,B) that could satisfy the first reply.
    ans = []
    for Q in components(g, ((1<<len(g))-1)^S):
        B = 0
        for a in bits(S):
            z = g[a] & Q
            if z and z != Q:
                return None
            if z: B |= 1<<a
        if not B or Q.bit_count()>5:
            return None
        if all(B & ~((1<<a)|g[a]) for a in bits(B)):
            ans.append((Q,B))
    return ans

def local_game(h,n,escape):
    # Mobile cops use C+i+j+x+v, with v also permanently guarded.
    # In escape mode a safe step into either touching X vertex counts as
    # indefinite evasion. This only helps a robber in an unknown completion.
    p = len(h)
    P = [h[u]|(1<<u) for u in range(p)]
    allowed = (1<<(n+2))-1
    C = (1<<n)-1
    pairs = [(a,b) for a in range(p) for b in range(a,p)]
    idx = {t:z for z,t in enumerate(pairs)}
    moves = [{idx[min(u,w),max(u,w)] for u in bits(P[a]) for w in bits(P[b])}
             for a,b in pairs]
    safe = [allowed & ~(P[a]|P[b]) for a,b in pairs]
    R = safe[:]
    while True:
        reply = []
        for m in R:
            z = m
            for u in bits(m): z |= h[u]
            reply.append(z)
        F = []
        for z,ms in enumerate(moves):
            m = R[z]
            for t in ms:
                m &= reply[t]
                if not m: break
            if escape: m |= safe[z] & ~C
            F.append(m)
        if F == R: break
        R = F
    return R[idx[n+2,n+2]] & C

def run():
    # Exactly two X vertices touching the critical C. The second replies
    # force them nonadjacent. All other X vertices miss C.
    tabs = {}
    example = None
    for F in nx.graph_atlas_g():
        n = len(F)
        if n < 3 or not nx.is_connected(F): continue
        g = [sum(1<<v for v in F[u]) for u in range(n)]
        if has_p6(g): continue
        # A chordal C loses to one mobile cop with x held throughout.
        if nx.is_chordal(F): continue
        Z = tabs.setdefault(n,Counter())
        Z['nonchordal_C'] += 1
        masks = {}
        for S in range(1,1<<n):
            if 2 <= S.bit_count() <= 5:
                q = valid_mask(g,S)
                if q: masks[S] = q
        # Enumerate unordered pairs, then quotient by Aut(C).
        seen = set()
        perms = None
        for S,T in combinations(masks,2):
            if (S,T) in seen: continue
            if not all(any((Q&U) and not (B&U) for Q,B in masks[V])
                       for V,U in ((S,T),(T,S))): continue
            h = joined(g,S,T)
            if max(m.bit_count() for m in h)>6 or has_p6(h): continue
            if perms is None:
                perms = list(nx.algorithms.isomorphism.GraphMatcher(F,F).isomorphisms_iter())
            for f in perms:
                s,t = (sum(1<<f[u] for u in bits(m)) for m in (S,T))
                seen.add(tuple(sorted((s,t))))
            Z['both_replies_rooted'] += 1
            if local_game(h,n,True):
                Z['survive_safe_exit_game'] += 1
                if local_game(h,n,False):
                    Z['survive_confined_on_this_core'] += 1
                if example is None:
                    example = (nx.to_graph6_bytes(F,header=False).strip(),S,T)
    for n,z in sorted(tabs.items()): print('|C|',n,dict(z))
    print('first safe-exit survivor',example)
run()
```
