```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from operator import or_
from collections import Counter
import networkx as nx
import numpy as np

M = [0,1,1,1,1,18,20,24,104,164,194,104,164,194,120,18833,9249,4673,46616,32888]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def join(it):
    return reduce(or_,it,0)

base = [int(a) for a in M]
for i,a in enumerate(M):
    for j in bits(a):
        base[j] |= 1<<i
B = len(base)
BN = [a|1<<i for i,a in enumerate(base)]
BV = (1<<B)-1
assert all(join(BN[i] for i in t)!=BV for t in combinations(range(B),3))
def shores(t):
    # Return all unordered, nonempty shore partitions; within-shore edges are free.
    out = []
    for k in (1,2,3):
        for L in combinations(t,k):
            if t[0] not in L:
                continue
            R = tuple(x for x in t if x not in L)
            if all(base[x]>>y&1 for x in L for y in R):
                out.append((L,R))
    return out
Ds = [t for t in combinations(range(B),4)
      if join(BN[i] for i in t)==BV and shores(t)]
print("minimum-order dominating biclique vertex sets in base:",len(Ds),
      "shore partitions:",sum(len(shores(t)) for t in Ds),flush=True)

for m in (1,4):
    # In the C4 substitution every minimum-order biclique projects to four
    # distinct base bags (otherwise a base triple dominates). The choices
    # within each of the four bags are equivalent under independent rotations.
    n = m*B
    V = (1<<n)-1
    A = [join(1<<j for j in range(n) if base[i//m]>>(j//m)&1 or
              (m==4 and i//m==j//m and (i-j)%4 in (1,3))) for i in range(n)]
    N = [a|1<<i for i,a in enumerate(A)]
    U = np.uint64
    W = (n+63)//64
    mask64 = (1<<64)-1
    def word(s,k):
        return U((s>>(64*k))&mask64)
    nb = [np.array([word(s,k) for s in N]) for k in range(W)]
    adj = [list(bits(s)) for s in N]
    safe = [word(V,k)^(z[:,None,None]|z[None,:,None]|z[None,None,:])
            for k,z in enumerate(nb)]
    tri = tuple(np.array(list(combinations_with_replacement(range(n),3))).T)
    def stats(x):
        z = [a[tri] for a in x]
        return (sum(int(v).bit_count() for a in z for v in a),
                int(np.count_nonzero(reduce(np.bitwise_or,z))))
    def fiber(x,T):
        return sum(int(a[T])<<(64*k) for k,a in enumerate(x))
    def predecessor(x,axes):
        out = []
        for k in range(W):
            w = np.zeros_like(safe[0])
            for i in range(n):
                if nb[k][i]:
                    np.bitwise_or(w,nb[k][i],out=w,where=(x[i//64]&U(1<<(i%64)))!=0)
            for axis in axes:
                y = np.moveaxis(w,axis,0)
                w = np.moveaxis(np.stack([np.bitwise_and.reduce(y[t],axis=0)
                                          for t in adj]),0,axis)
            out.append(safe[k]&w)
        return out

    # Nonchordal-component masks for frozen guard pairs. In a C4 bag, a
    # safe vertex opposite a guard is isolated outside that guard's closed
    # neighborhood. Every safe vertex in an unoccupied bag lies on its C4.
    if m==4:
        blocked = [join(15<<(4*j) for j in bits(BN[i//4])) for i in range(n)]
        rooted = []
        for k in range(W):
            z = np.array([word(s,k) for s in blocked])
            rooted.append(word(V,k)^(z[:,None,None]|z[None,:,None]|z[None,None,:]))
    else:
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from((i,j) for i in range(n) for j in bits(A[i]) if j>i)
        h = np.zeros((n,n),dtype=U)
        for a,b in combinations_with_replacement(range(n),2):
            sub = g.subgraph(list(bits(V&~(N[a]|N[b]))))
            v = join(1<<r for s in nx.connected_components(sub)
                     if len(s)>=4 and not nx.is_chordal(sub.subgraph(s)) for r in s)
            h[a,b] = h[b,a] = U(v)
        rooted = [safe[0]&h[:,:,None]&h[:,None,:]&h[None,:,:]]

    # Now compute the actual game with two stationary guards, not just its
    # necessary cycle test. The moving cop may use the whole graph. The guards
    # stay on duty: moving into either closed neighborhood is losing.
    x = safe
    hist = []
    guardpairs = tuple(np.array([(a,b,c) for a in range(n) for b in range(a,n)
                                 for c in range(n)]).T)
    while True:
        hist.append(sum(int(v).bit_count() for w in x for v in w[guardpairs]))
        y = predecessor(x,(2,))
        if all(np.array_equal(a,b) for a,b in zip(x,y)):
            break
        x = y
    joint = [w & w.transpose(0,2,1) & w.transpose(2,1,0) for w in x]
    assert all(not np.any(v&~w) for v,w in zip(joint,rooted))
    pr = predecessor(rooted,(0,1,2))
    pj = predecessor(joint,(0,1,2))
    print("order; fixed-two-guard iteration (unordered guard pair, distinguished third):",
          n,hist,flush=True)
    for name,x in [('cycle at root',rooted),('one move to cycle-tested reply',pr),
                   ('evades every fixed guard pair',joint),('one move to guard-winning reply',pj)]:
        profile = Counter()
        for d in Ds:
            t = tuple(i*m for i in d)
            profile[sum(bool(fiber(x,T)) for T in combinations(t,3))] += 1
        print(name,"(states,nonempty multisets)",stats(x),
              "minimum bicliques by # viable omissions (representative per base set):",
              sorted(profile.items()))
    for i in range(4):
        C = tuple(j*m for j in range(4) if j!=i)
        r = (4+i)*m
        dests = {tuple(sorted(t)) for t in product(*(adj[c] for c in C))}
        least = [n+1,n+1]
        bad = [0,0]
        separating = None
        for T in sorted(dests):
            w = [(N[r]&fiber(z,T)).bit_count() for z in (rooted,joint)]
            for j,u in enumerate(w):
                least[j] = min(least[j],u)
                bad[j] += u==0
            if w[0] and not w[1] and separating is None:
                separating = T,list(bits(N[r]&fiber(rooted,T)))
        print("omitted,root,moves; minimum replies and #killer moves [cycle,exact];"
              " first separating move and cycle-tested replies:",
              i,r,len(dests),least,bad,separating,flush=True)
```
