```python
from itertools import product, permutations
from collections import Counter

V = range(50)
ALL = (1 << 50) - 1
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def P(i,j): return 5*(i%5) + j%5
def Q(k,l): return 25 + 5*(k%5) + l%5
H = [0]*50
def edge(x,y):
    H[x] |= 1 << y
    H[y] |= 1 << x
for i,j in product(range(5), repeat=2):
    edge(P(i,j),P(i,j+1))
    edge(Q(i,j),Q(i,j+2))
    for k in range(5):
        edge(P(i,j),Q(k,i*k+j))
assert all(H[v].bit_count()==7 for v in V)
assert all((H[v]&H[w]).bit_count()==1-((H[v]>>w)&1)
           for v in V for w in range(v))

def auto(f):
    return sorted(f)==list(V) and all(
        sum(1<<f[w] for w in bits(H[v]))==H[f[v]] for v in V)

def translation(a,b,c):
    return tuple([P(i+a,j-b*i+c) for i,j in product(range(5),repeat=2)]
                 + [Q(k+b,l+a*k+a*b+c) for k,l in product(range(5),repeat=2)])
T = {p:translation(*p) for p in product(range(5),repeat=3)}
perms = set(T.values())
assert len(perms)==125 and all(auto(f) for f in perms)
assert all(tuple(f[g[v]] for v in V) in perms for f in perms for g in perms)
swap = tuple([Q(i,2*j) for i,j in product(range(5),repeat=2)]
             + [P(-2*k,2*l) for k,l in product(range(5),repeat=2)])
assert auto(swap)
assert {f[0] for f in perms} | {swap[f[0]] for f in perms} == set(V)

# Kernel of Aut(H)_0 acting on its seven neighbors: between any
# two second-layer cells the edges form a matching.
nbr = list(bits(H[0]))
cells = [list(bits(H[x] & ~1)) for x in nbr]
transfers = [cells[0]] + [
    [next(iter(bits(H[x] & sum(1<<v for v in C)))) for x in cells[0]]
    for C in cells[1:]]
assert all(sorted(A)==sorted(C) for A,C in zip(transfers,cells))
kernel = 0
for pi in permutations(range(6)):
    f = list(V)
    for A in transfers:
        for i in range(6):
            f[A[i]]=A[pi[i]]
    kernel += auto(f)
assert kernel==1
print("Transitive; local kernel",kernel,
      "; |Aut(H)| divides 50*7!, whose 5-part is 125; T is Sylow.",flush=True)

def orbits(f):
    left=set(V)
    out=[]
    while left:
        v=min(left); O=[]
        while v in left:
            left.remove(v); O.append(v); v=f[v]
        assert v==O[0]
        out.append(tuple(O))
    return out

F = {p:orbits(f) for p,f in T.items() if all(f[v]!=v for v in V)}
assert all([len(C) for C in O]==[5]*10 for O in F.values())
def matrix(O):
    return [[sum(((H[C[0]]>>w)&1)<<i for i,w in enumerate(D)) for D in O] for C in O]
M = {p:matrix(O) for p,O in F.items()}
rot = [[((x<<i)|(x>>(5-i)))&31 for i in range(5)] for x in range(32)]

def conjugator(p,q):
    # Equivariant maps have the form (cycle i, position d) -> (j, d+s).
    A,B=M[p],M[q]
    opts={i:[(j,s) for j in range(10) if A[i][i]==B[j][j]
             for s in range(5)] for i in range(10)}
    def solve(opts,chosen):
        if not opts:
            f=list(V)
            for i,(j,s) in chosen.items():
                for d,v in enumerate(F[p][i]):
                    f[v]=F[q][j][(d+s)%5]
            assert auto(f) and all(f[T[p][v]]==T[q][f[v]] for v in V)
            return tuple(f)
        i=min(opts,key=lambda k:len(opts[k]))
        for j,s in opts[i]:
            rest={k:[(l,t) for l,t in opts[k] if l!=j and
                     rot[A[i][k]][(t-s)%5]==B[j][l]] for k in opts if k!=i}
            if all(rest.values()):
                f=solve(rest,dict(chosen)|{i:(j,s)})
                if f is not None: return f
        return None
    return solve(opts,{})

classes={}
for p in F:
    for r in classes:
        if conjugator(r,p) is not None:
            classes[r].append(p)
            break
    else:
        classes[p]=[p]
print("FPF elements in Sylow:",len(F),"; full Aut(H) conjugacy reps:",
      [(p,len(L)) for p,L in classes.items()],flush=True)

def completion(S):
    A=H.copy()
    for s in S:
        for v in bits(H[s]):
            A[v] |= H[s] & ~(1<<v)
    return A

def dom5(A):
    B=[n|(1<<i) for i,n in enumerate(A)]
    def go(U,avail,k):
        if not U: return ()
        if not k: return None
        if k==1:
            return next(((i,) for i in bits(avail) if not U & ~B[i]),None)
        x=min(bits(U),key=lambda u:(B[u]&avail).bit_count())
        choices=sorted(bits(B[x]&avail),key=lambda v:-(U&B[v]).bit_count())
        for v in choices:
            avail ^= 1<<v
            ans=go(U & ~B[v],avail,k-1)
            if ans is not None: return (v,)+ans
        return None
    D=go(ALL,ALL,5)
    if D is not None:
        assert len(D)<=5 and all(any(B[v]>>w&1 for v in D) for w in V)
    return D

def path8(A):
    def go(v,free,d):
        if d==8: return (v,)
        ext=A[v]&free
        nxt=free & ~(A[v]|(1<<v))
        if nxt.bit_count()<7-d: return None
        for w in bits(ext):
            ans=go(w,nxt,d+1)
            if ans is not None: return (v,)+ans
        return None
    for v in V:
        ans=go(v,ALL ^ (1<<v),1)
        if ans:
            assert len(set(ans))==8 and all(
                ((A[x]>>ans[j])&1)==(j==i+1)
                for i,x in enumerate(ans) for j in range(i+1,8))
            return ans
    return None

for p,L in classes.items():
    O=F[p]
    print("rep",p,"cycles",O,flush=True)
    for delete in (0,1):
        cnt=Counter(); ex={}
        for i,C in enumerate(O):
            S=C[delete:]
            A=completion(S)
            D=dom5(A); W=path8(A)
            key=(W is not None,D is not None)
            cnt[key]+=1
            ex.setdefault(key,(i,S,W,D))
        print("delete",delete,"(has P8, has dom<=5)",dict(cnt),
              "examples (cycle,S,path,dom)",ex,flush=True)
```

