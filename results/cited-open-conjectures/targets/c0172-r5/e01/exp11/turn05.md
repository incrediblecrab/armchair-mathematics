```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver

K=(1,2,4,8)
cap=np.array([15 if m.bit_count()>=3 else m for m in range(16)])
lab=np.array([1+2*bool(m&4)+4*bool(m&8)+8*((m&12)==12) for m in range(16)],np.uint8)
S=[(a,c,i,o) for a,c in product(K,repeat=2) for i,o in product(range(1,16),repeat=2)
   if cap[i]==i and cap[o]==o and i&(1|c)==1|c and o&a==a]
N=len(S)
ix=np.full((9,9,16,16),-1)
for j,s in enumerate(S): ix[s]=j
pre=[[k for k,(b,d,u,v) in enumerate(S) if (a,c)==(b,d)
      and cap[i|u]==15 and cap[o|v]==15] for a,c,i,o in S]
post=[[k for k,(b,d,u,v) in enumerate(S) if (a,c)==(b,d)
       and (u==15 or u&i==i) and (v==15 or v&o==o)] for a,c,i,o in S]
def expand(D):
    L=np.stack([np.bitwise_or.reduce(D[ks],axis=0) for ks in pre])
    return np.stack([np.bitwise_or.reduce(L[:,ks],axis=1) for ks in post],axis=1)
@lru_cache(None)
def tris(a,b):
    if b<=a+1: return ((),)
    return tuple(l+r+((a,k,b),) for k in range(a+1,b)
                 for l in tris(a,k) for r in tris(k,b))
def hexraw(t):
    adj=[set() for _ in range(6)]
    for face in t:
        for i,j in combinations(face,2): adj[i].add(j); adj[j].add(i)
    D=np.zeros((N,N),np.uint8)
    for z in product(K,repeat=6):
        a,x,b,d,y,c=z
        m=[int(i<3) for i in range(6)]
        for i in range(6):
            for j in adj[i]: m[i]|=z[j]
        if any(m[i].bit_count()<min(3,len(adj[i])+int(i<3)) for i in (1,4)): continue
        D[ix[a,c,cap[m[0]],cap[m[5]]],ix[b,d,cap[m[2]],cap[m[3]]]] |= lab[a|x|b]
    return D
@lru_cache(None)
def path(e,p):
    if not p: return frozenset((a,b,a,b,a|b) for a,b in product(K,repeat=2))
    return frozenset((a,f,t,v,m|v) for a,f,r,t,m in path(e,p-1) for v in K
                     if (e|r|v).bit_count()>=3)
@lru_cache(None)
def paths(e,p,pos,value):
    return np.array([v for v in path(e,p) if v[pos]==value],dtype=int).reshape(-1,5).T
def fanraw(p,q):
    D=np.zeros((N,N),np.uint8)
    for a,d in product(K,repeat=2):
        _,f,r,b,m=paths(1|d,p,0,a)[:,:,None]
        c,g,t,_,n=paths(a,q,3,d)[:,None,:]
        L=ix[a,c,cap[1|f|n],cap[a|g]]
        R=ix[b,d,cap[1|d|r],cap[m|t]]
        np.bitwise_or.at(D,(L,R),lab[m])
    return D
for e in set(K)|{1|d for d in K}:
    k,per=(4,4) if e.bit_count()==1 else (7,1)
    assert path(e,k)==path(e,k+per)
M={('H',j):expand(hexraw(t)) for j,t in enumerate(tris(0,5))}
for p,q in product(range(11),range(8)):
    if p==q==1: continue
    D=fanraw(p,q)
    for sign,T in (('+',D),('-',D.T)): M[sign,p,q]=expand(T)
pop=np.array([i.bit_count() for i in range(16)],np.uint8)
keys=[]
rep={}
for k in sorted(M,key=lambda k:int(pop[M[k]].sum())):
    j=next((j for j,t in enumerate(keys) if np.all((M[t]&M[k])==M[t])),len(keys))
    if j==len(keys): keys.append(k)
    rep[k]=j
print('representatives, minima:',len(M),len(keys),flush=True)
def rows(m):
    return tuple(tuple(int.from_bytes(x,'little') for x in
                       np.packbits((m&(1<<h))!=0,axis=1,bitorder='little'))
                 for h in range(4))
R=[rows(M[k]) for k in keys]
T=[rows(M[k].T) for k in keys]
J=range(len(R))
def image(f,rr):
    v=0
    while f:
        b=f&-f
        v|=rr[b.bit_length()-1]
        f-=b
    return v
def step(F,R):
    f,x,y,z=F
    a,b,c,d=R
    return (image(f,a),image(x,a)|image(f,b),image(y,a)|image(f,c),
            image(z,a)|image(y,b)|image(x,c)|image(f,d))
def advance(fs,alphabet):
    fs={step(f,r) for f in fs for r in alphabet}
    a=[]
    for f in sorted(fs,key=lambda f:sum(x.bit_count() for x in f)):
        if not any(all((x&y)==x for x,y in zip(g,f)) for g in a): a.append(f)
    return a
def compatible(f,b):
    return bool((f[0]&b[3])|(f[1]&b[2])|(f[2]&b[1])|(f[3]&b[0]))
anchor=(2,1,3,3)
A=(1<<S.index(anchor),0,0,0)
F,B=[[ [A] ] for _ in range(2)]
for _ in range(5):
    F.append(advance(F[-1],R))
    B.append(advance(B[-1],T))
print('forward/backward minimal layer sizes:',list(map(len,F)),list(map(len,B)))
print('fixed-anchor universal rich loops:',
      [(n,all(compatible(f,b) for f in F[n//2] for b in B[(n+1)//2]))
       for n in range(5,11)],flush=True)

def rotations(w):
    return tuple(w[i:]+w[:i] for i in range(len(w)))
todo4={w for w in product(J,repeat=4) if w==min(rotations(w))}
todo2=set(combinations_with_replacement(J,2))
print('initial 4-sector rotation classes:',len(todo4),flush=True)
for s in [anchor]+[s for s in S if s[0] in (1,2) and s!=anchor]:
    A=(1<<S.index(s),0,0,0)
    f=[step(A,r) for r in R]
    b=[step(A,t) for t in T]
    todo2={w for w in todo2 if not any(compatible(f[i],b[j]) for i,j in rotations(w))}
    if todo4:
        f2=[[step(f[i],R[j]) for j in J] for i in J]
        b2=[[step(b[l],T[k]) for l in J] for k in J]
        failed={w for w in todo4 if not any(compatible(f2[i][j],b2[k][l])
                                            for i,j,k,l in rotations(w))}
        if failed!=todo4:
            print('four sectors anchor',s,'new classes',len(todo4)-len(failed),
                  'remaining',len(failed),flush=True)
        todo4=failed
    if not (todo2 or todo4): break
print('remaining four-sector words:',[tuple(keys[i] for i in w) for w in sorted(todo4)[:10]],
      'total classes',len(todo4))
print('two-sector classes without three-color anchored witness:',len(todo2),flush=True)

# For two sectors the hub can have degree 2 and some seam neighbors can
# coincide. For any residual pair, explicitly merge repeated edges and
# evaluate the paper's actual degree threshold, not the transfer threshold.
def graph(word):
    n=len(word)
    adj=[set() for _ in range(1+2*n)]
    def edge(u,v):
        assert u!=v
        adj[u].add(v); adj[v].add(u)
    def private(k):
        start=len(adj)
        adj.extend(set() for _ in range(k))
        return list(range(start,start+k))
    for j,key in enumerate(word):
        a=1+2*j; c=a+1
        b=1+2*((j+1)%n); d=b+1
        p,q=(1,1) if key[0]=='H' else key[1:]
        I=[a]+private(p)+[b]
        O=[c]+private(q)+[d]
        for u in I: edge(0,u)
        for P in (I,O):
            for u,v in zip(P,P[1:]): edge(u,v)
        edge(a,c); edge(b,d)
        if key[0]=='H':
            z=(a,I[1],b,d,O[1],c)
            for face in tris(0,5)[key[1]]:
                for i,k in combinations(face,2): edge(z[i],z[k])
        else:
            for u in I: edge(u,d if key[0]=='+' else c)
            for v in O: edge(v,a if key[0]=='+' else b)
    return adj
def sat_check(adj):
    def var(v,c): return 1+4*v+c
    clauses=[[var(0,0)]]
    for v,ns in enumerate(adj):
        clauses.append([var(v,c) for c in range(4)])
        clauses.extend([-var(v,c),-var(v,d)] for c,d in combinations(range(4),2))
        r=min(3,len(ns))
        if r:
            for outside in combinations(range(4),5-r):
                clauses.append([var(w,c) for w in ns for c in outside])
    with Solver(name='g3',bootstrap_with=clauses) as sat:
        if not sat.solve(): return False
        yes=set(x for x in sat.get_model() if x>0)
    z=[next(c for c in range(4) if var(v,c) in yes) for v in range(len(adj))]
    assert all(len({z[w] for w in ns})>=min(3,len(ns)) for ns in adj)
    return True
checked=0
for k,t in combinations_with_replacement(M,2):
    if tuple(sorted((rep[k],rep[t]))) not in todo2: continue
    adj=graph((k,t))
    if not sat_check(adj):
        print('UNSAT two-sector graph',(k,t),'adjacency',list(map(sorted,adj)),flush=True)
        break
    checked+=1
else:
    print('two sectors: all',len(M)*(len(M)+1)//2,'representative pairs accepted;',
          checked,'residual pairs verified by direct SAT models',flush=True)
```
