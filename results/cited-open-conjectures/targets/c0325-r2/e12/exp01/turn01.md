```python
from pathlib import Path
import tempfile

root = Path(tempfile.mkdtemp(prefix="sixred_"))
src = r'''
from collections import defaultdict, Counter

# An affine pseudoline arrangement: parallel classes in decreasing slope order,
# members bottom to top at the left end, and finite vertices west to east per wire.
def moves(A):
    D,O = A
    left = sum(D, ())
    G = defaultdict(list)
    stars = defaultdict(set)
    below = 0
    for i in left:
        u = 1 << i
        s = below
        below |= u
        for j in range(len(O[i])+1):
            G[s].append((s|u,u,j))
            G[s|u].append((s,u,j))
            if j < len(O[i]):
                v = O[i][j]
                stars[v].update((s,s|u))
                s ^= v ^ u
                stars[v].update((s,s|u))
    for v,T in stars.items():
        assert len(T) == 2*v.bit_count()
        for s in T:
            assert s^v in T
            G[s].append((s^v,v,-1))
    return G

def spec(D,n,g,parallel,slot=0):
    # g is a gap index, or the index of the class being joined.
    before = sum(D[:g], ())
    after = sum(D[g+int(parallel):], ())
    prefix = D[g][:slot] if parallel else ()
    M = lambda a: sum(1<<i for i in a)
    C = (prefix+(n,)+D[g][slot:],) if parallel else ((n,),)
    return D[:g]+C+D[g+int(parallel):], M(before+prefix), M(after+prefix)

def extensions(A,G,S,anchor=0,blue=False):
    D,O = A
    N,start,end = S
    n = len(O)
    if anchor & ~(start^end):
        return
    path = []
    def walk(s,hit):
        if s == end:
            if not hit:
                return
            u = 1<<n
            old = [list(z) for z in O]
            for v,j in path:
                if j>=0:
                    old[v.bit_length()-1].insert(j,v|u)
                else:
                    w = v
                    while w:
                        bit=w&-w
                        line=old[bit.bit_length()-1]
                        line[line.index(v)] = v|u
                        w -= bit
            yield N, tuple(map(tuple,old))+(tuple(v|u for v,j in path),)
            return
        remaining = s^end
        for t,v,j in G[s]:
            if v & ~remaining:
                continue
            if not hit and v & anchor and v!=anchor:
                continue
            if blue and v>>6 and (v&63).bit_count()!=1:
                continue
            path.append((v,j))
            yield from walk(t,hit or v==anchor)
            path.pop()
    yield from walk(start,not anchor)

def canonical(A):
    D,O = A
    n = len(O)
    best = None
    for mirror in (False,True):
        L = list(D) if not mirror else [z[::-1] for z in D[::-1]]
        orders = list(O)
        for k in range(2*len(D)):
            p = sum(L,())
            img = [0]*n
            for j,i in enumerate(p):
                img[i]=1<<j
            vs = {v:sum(img[i] for i in range(n) if v>>i&1)
                  for row in O for v in row}
            key = (tuple(map(len,L)),tuple(tuple(vs[v] for v in orders[i]) for i in p))
            if best is None or key<best:
                best = key
            z=L.pop(0)
            L.append(z[::-1])
            for i in z:
                orders[i]=orders[i][::-1]
    return best

def red_seeds():
    states = [(((0,),),((),))]
    for n in range(1,6):
        nxt=[]
        for A in states:
            D,O=A
            G=moves(A)
            for S in (spec(D,n,len(D),False),
                      spec(D,n,len(D)-1,True,len(D[-1]))):
                nxt.extend(extensions(A,G,S))
        states=nxt
        print("reds",n+1,"marked sweep types",len(states),flush=True)
    seeds={}
    for A in states:
        vs={v for row in A[1] for v in row}
        if len(vs)>=6:
            seeds.setdefault(canonical(A),A)
    return list(seeds.values())
'''
(root/"search.py").write_text(src)
import sys, pickle
sys.path.insert(0,str(root))
import search
seeds=search.red_seeds()
(root/"seeds.pkl").write_bytes(pickle.dumps(seeds))
from collections import Counter
print("workspace",str(root))
print("unmarked seeds with >=6 finite vertices, by vertex count:",
      sorted(Counter(len(set(sum(A[1],()))) for A in seeds).items()))
```
