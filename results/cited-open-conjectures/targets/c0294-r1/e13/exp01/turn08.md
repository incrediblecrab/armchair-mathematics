```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def instance(lengths, mode):
    P=IDPool()
    V=tuple(range(sum(lengths)))
    cycles=[]
    s,p={},{}
    k=0
    for l in lengths:
        A=V[k:k+l]
        cycles.append(A)
        for i,u in enumerate(A):
            s[u],p[u]=A[(i+1)%l],A[i-1]
        k+=l
    e={(u,v):P.id(('e',u,v)) for u in V for v in V if u!=v}
    eq={(u,v):P.id(('eq',u,v)) for u,v in combinations(V,2)}
    col=[[P.id(('col',u,i)) for i in range(5)] for u in V]
    cl=[]
    m=lengths[0]
    order=(0,m)+tuple(u for u in V if u not in (0,m))
    for k,u in enumerate(order):
        cl.append(col[u])
        cl.extend([-a,-b] for a,b in combinations(col[u],2))
        for i in range(1,5):
            cl.append([-col[u][i]]+[col[v][i-1] for v in order[:k]])
    for row in zip(*col):
        cl.extend(CardEnc.atmost(list(row),5,vpool=P,encoding=EncType.seqcounter).clauses)
    for (u,v),z in eq.items():
        a,b=e[u,v],e[v,u]
        cl.extend([[a,b,z],[-a,-b],[-a,-z],[-b,-z]])
        for i,j in zip(col[u],col[v]):
            cl.extend([[-i,-j,z],[-z,-i,j],[-z,i,-j]])
    if mode=='bothbad':
        for u,v,w in combinations(V,3):
            a,b,c=eq[u,v],eq[u,w],eq[v,w]
            cl.extend([[-a,-b,c],[-a,-c,b],[-b,-c,a]])
    for A in cycles:
        for u in A: cl.append([e[u,s[u]]])
    hp={}
    if mode=='bothbad':
        for A in cycles:
            for u,v in product(A,A):
                h=hp[u,v]=P.id(('hp',u,v))
                if u==v:
                    cl.append([h])
                else:
                    w=s[u]
                    while w!=v:
                        cl.append([-e[u,s[w]],-e[w,s[v]],h])
                        w=s[w]
    for C,D in combinations(cycles,2):
        for A,B in ((C,D),(D,C)):
            for u,w in combinations(A,2):
                z=P.id(('twopath',u,w))
                for v in B:
                    cl.extend([[-e[u,s[v]],-e[v,s[w]],z],
                               [-e[w,s[v]],-e[v,s[u]],-z]])
            for u in A:
                T={}
                for v in B:
                    if mode=='bothbad':
                        t=T[v]=P.id(('through',u,v))
                        for b in B: cl.append([-e[u,s[b]],-hp[b,v],t])
                    cl.append([-e[u,s[v]],-e[v,s[u]]])
                if mode=='bothbad':
                    for w in A:
                        k=P.id(('bridge',u,w))
                        for v in B: cl.append([-T[v],-e[v,s[w]],k])
                        cl.append([-k,-hp[w,u]])
                        if 3<=(w-u)%len(A)<min(len(A),len(B)):
                            cl.append([-k,-e[w,s[u]]])
    def good(A,B):
        for u,v in product(A,B):
            cl.append([-e[u,v],eq[tuple(sorted((s[u],p[v]))) ]])
    def bad(A,B,anchor):
        bs=[]
        for u,v in ([(A[0],B[0])] if anchor else product(A,B)):
            a,z=e[u,v],e[s[u],p[v]]
            if anchor:
                cl.extend([[a],[z]])
            else:
                b=P.id(('bad',u,v))
                cl.extend([[-b,a],[-b,z],[-a,-z,b]])
                bs.append(b)
        if not anchor: cl.append(bs)
    if mode=='bothbad':
        bad(cycles[0],cycles[1],True)
        bad(cycles[1],cycles[0],False)
    elif mode=='bothgood':
        good(cycles[0],cycles[1])
        good(cycles[1],cycles[0])
    else:
        for i,A in enumerate(cycles):
            B=cycles[(i+1)%3]
            bad(A,B,i==0)
            good(B,A)
        for u,v,w in product(*cycles):
            cl.extend([[-e[u,s[v]],-e[v,s[w]],-e[w,s[u]]],
                       [-e[u,s[w]],-e[w,s[v]],-e[v,s[u]]]])
    return cl,e,cycles

def ham(E,V):
    T=set(V)
    E={uv:z for uv,z in E.items() if uv[0] in T and uv[1] in T}
    cl=[]
    for u in V:
        for j in (0,1):
            row=[z for uv,z in E.items() if uv[j]==u]
            cl.append(row)
            cl.extend([-a,-b] for a,b in combinations(row,2))
    with Solver(name='m22',bootstrap_with=cl) as so:
        while so.solve():
            M=set(so.get_model())
            f={u:v for (u,v),z in E.items() if z in M}
            left=set(V)
            paths=[]
            while left:
                a=min(left)
                path=[]
                while a in left:
                    left.remove(a)
                    path.append(a)
                    a=f[a]
                paths.append(path)
            if len(paths)==1: return paths[0]
            for path in paths: so.add_clause([-E[u,f[u]] for u in path])
    return None

def exact(L,mode,budget):
    cl,e,Cs=instance(L,mode)
    blocks=0
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as so:
        while True:
            so.conf_budget(budget)
            sat=so.solve_limited()
            if sat is None: return 'pending',blocks,so.accum_stats()['conflicts']
            if sat is False:
                proof=so.get_proof()
                break
            M=set(so.get_model())
            E={uv:z for uv,z in e.items() if z in M}
            found=False
            for j in range(2,len(Cs)+1):
                for sub in combinations(Cs,j):
                    V=sum(sub,())
                    H=ham(E,V)
                    if H:
                        assert len(H)==len(set(H))==len(V) and set(H)==set(V)
                        block=[-e[u,v] for u,v in zip(H,H[1:]+H[:1])]
                        assert all(-a in M for a in block)
                        cl.append(block)
                        so.add_clause(block)
                        blocks+=1
                        found=True
                if found: break
            if not found: return 'no merge',blocks,sorted(E)
    adds=0
    with Solver(name='m22',bootstrap_with=cl) as ck:
        for line in proof:
            if line.startswith('d '): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-a for a in row])[0],(mode,L,adds,row)
            ck.add_clause(row)
            adds+=1
        assert not ck.propagate()[0],(mode,L,'no unit contradiction')
    return 'RUP',blocks,adds

start=monotonic()
for mode,k in [('bothbad',2),('bothgood',2),('ring',3)]:
    shapes=([(12,13),(10,12)] if mode=='bothbad' else
            [L for L in combinations_with_replacement(range(3,23),k)
             if sum(L)<=22 or sum(L)==25])
    counts=Counter()
    pending=[]
    for i,L in enumerate(shapes):
        r=exact(L,mode,500000 if mode=='bothbad' else 50000)
        if r[0]=='RUP':
            counts['verified']+=1
            counts['blockers']+=r[1]
            counts['rup']+=r[2]
        else:
            pending.append(L)
        if mode=='bothbad' or r[0]!='RUP':
            print(mode,L,str(r)[:500],flush=True)
        if r[0]=='no merge' or monotonic()-start>235:
            break
    print(mode,"types",len(shapes),dict(counts),"pending",pending,
          "unattempted",shapes[i+1:],"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235: break
```
