```python
from itertools import product, combinations
from collections import deque, Counter
from time import monotonic

# Strengthen the three-wide tube test: independently guard ANY subset of
# the four slice faces at each step. The two degree-three apices stay bare.
colors = range(4)
abc = (0,1,2)
rawrows = list(product(colors, repeat=3))
words = [''.join('L' if i in s else 'R' for i in range(4))
         for s in combinations(range(4),2)]
letters = [(w,g) for w in words for g in range(16)]
sat = [15 if m.bit_count() >= 3 else m for m in range(16)]
def norm(b):
    return tuple(list(dict.fromkeys(b)).index(c) for c in b)
def inside(b):
    return (1<<b[1], (1<<b[0]) | (1<<b[2]), 1<<b[1])
def geometry(w):
    i=j=0
    cross=[(i,j)]
    faces=[]
    for c in w:
        if c=='L':
            faces.append((i,i+1,3+j))
            i+=1
        else:
            faces.append((i,3+j,3+j+1))
            j+=1
        cross.append((i,j))
    return cross,faces
geom={w:geometry(w) for w in words}

def experiment(rainbow_only):
    rows = [b for b in rawrows if not rainbow_only or len(set(b))==3]
    patterns = sorted(set(map(norm,rows)))
    states=[]
    byp={}
    for p in patterns:
        byp[p]=[]
        for m in product(*[[z for z in range(1,16) if sat[z]==z and z&h==h]
                           for h in inside(p)]):
            byp[p].append((len(states),m))
            states.append((p,m))
    idx={s:i for i,s in enumerate(states)}
    # Downward closure is exact for existential acceptance: an actual
    # state with larger masks can simulate every suffix of a smaller one.
    down=[sum(1<<j for j,n in byp[p] if all((x&y)==x for x,y in zip(n,m)))
          for p,m in states]
    seed=0
    for h in colors:
        m=tuple(sat[z|(1<<h)] for z in inside(abc))
        seed |= down[idx[abc,m]]
    final=sum(1<<i for i,m in byp[abc]
              if any(all(sat[z|(1<<h)]==15 for z in m) for h in colors))
    ren={}
    for b in rows:
        order=list(dict.fromkeys(b))
        order+=sorted(set(colors)-set(order))
        ren[b]=[sum(1<<j for j,c in enumerate(order) if z>>c&1) for z in range(16)]
    trans=[]
    for w,g in letters:
        cross,fs=geom[w]
        marked=[f for t,f in enumerate(fs) if g>>t&1]
        covered=set().union(*map(set,marked))
        T=[0]*len(states)
        for p in patterns:
            inc=[0,0,0]
            for i,j in cross:
                inc[j] |= 1<<p[i]
            for b in rows:
                both=p+b
                if any(len({both[k] for k in f})!=3 for f in marked):
                    continue
                m=tuple(15 if 3+j in covered else ren[b][sat[z|inc[j]]]
                        for j,z in enumerate(inside(b)))
                succ=down[idx[norm(b),m]]
                extra=[15 if i in covered else 0 for i in range(3)]
                for i,j in cross:
                    extra[i] |= 1<<b[j]
                a0,a1,a2=extra
                for i,(x,y,z) in byp[p]:
                    if sat[a0|x]==sat[a1|y]==sat[a2|z]==15:
                        T[i] |= succ
        trans.append(T)
    def maximal(S):
        tops=[]
        while S:
            i=S.bit_length()-1
            tops.append(i)
            S &= ~down[i]
        return tops
    def advance(tops,T):
        out=0
        for i in tops:
            out |= T[i]
        return out

    cycles=Counter()
    bad_homogeneous=[]
    for k,T in enumerate(trans):
        S=seed
        seen={}
        while S not in seen:
            r=len(seen)
            if not S&final:
                bad_homogeneous.append((letters[k],r))
            seen[S]=r
            S=advance(maximal(S),T)
        cycles[seen[S],len(seen)-seen[S]]+=1
    print("rainbow-only" if rainbow_only else "all rows", "states:",len(states),
          "96 homogeneous cycles (start, period):", sorted(cycles.items()),
          "first nonacceptances:",bad_homogeneous[:6],flush=True)

    basis={seed}
    q=deque([(seed,())])
    expanded=0
    deadline=monotonic()+80
    while q:
        S,path=q.popleft()
        if S not in basis:
            continue
        if monotonic()>deadline:
            print("mixed search incomplete; expanded, basis:",expanded,len(basis),flush=True)
            return "limit",None
        expanded+=1
        tops=maximal(S)
        for k,T in enumerate(trans):
            V=advance(tops,T)
            if not V&final:
                witness=path+(k,)
                print("rejecting sequence:",[letters[t] for t in witness],flush=True)
                return "reject",witness
            if V in basis or any(U&V==U for U in basis):
                continue
            basis.difference_update([U for U in basis if U&V==V])
            basis.add(V)
            q.append((V,path+(k,)))
    # Verify a finite invariant independently of the queue history.
    assert any(U&seed==U for U in basis)
    assert all(U&final for U in basis)
    for S in basis:
        tops=maximal(S)
        for T in trans:
            V=advance(tops,T)
            assert any(U&V==U for U in basis)
    print("ALL mixed guarded tubes accepted. Expanded:",expanded,
          "invariant sets:",len(basis),"verified invariant transitions:",len(basis)*96,
          "maximal-state counts:", sorted(Counter(len(maximal(U)) for U in basis).items()),
          flush=True)
    return "universal",None

status,path=experiment(True)
if status!="universal":
    status,path=experiment(False)
    if status=="reject":
        # Independent check on the explicit original graph, including every guard.
        from pysat.solvers import Solver
        adj=[set() for _ in range(3*(len(path)+1))]
        def edge(u,v):
            adj[u].add(v)
            adj[v].add(u)
        def apex(neighbors):
            v=len(adj)
            adj.append(set())
            for u in neighbors:
                edge(u,v)
        for r in range(len(path)+1):
            edge(3*r,3*r+1)
            edge(3*r+1,3*r+2)
        apex(range(3))
        apex(range(3*len(path),3*len(path)+3))
        for r,k in enumerate(path):
            w,g=letters[k]
            es,fs=geom[w]
            for i,j in es:
                edge(3*r+i,3*r+3+j)
            for t,f in enumerate(fs):
                if g>>t&1:
                    apex([3*r+i for i in f])
        X=lambda u,c:1+4*u+c
        with Solver(name='g3') as sol:
            for v,N in enumerate(adj):
                sol.add_clause([X(v,c) for c in colors])
                for a,b in combinations(colors,2):
                    sol.add_clause([-X(v,a),-X(v,b)])
                for bad in combinations(colors,min(3,len(N))-1):
                    sol.add_clause([X(u,c) for u in N for c in colors if c not in bad])
            ans=sol.solve()
            print("original-neighborhood SAT check:",ans,"vertices:",len(adj),
                  "edges:",sum(map(len,adj))//2)
            assert not ans
```
