```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from hashlib import sha256
from time import monotonic
import pysat
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# One self-contained replay of the entire 25-vertex ordering certificate.
# Fix a factor minimizing (number of cycles, increasing list of lengths).
# A pair/triple may omit either zero vertices or at least one 3+-cycle.
def shapes(k):
    return [L for L in combinations_with_replacement(range(3,23),k)
            if sum(L)<=22 or sum(L)==25]

def instance(L,mode):
    P=IDPool()
    V=tuple(range(sum(L)))
    Cs=[]
    s,p={},{}
    k=0
    for l in L:
        A=V[k:k+l]
        Cs.append(A)
        for i,u in enumerate(A):
            s[u],p[u]=A[(i+1)%l],A[i-1]
        k+=l
    e={(u,v):P.id(('e',u,v)) for u in V for v in V if u!=v}
    eq={(u,v):P.id(('eq',u,v)) for u,v in combinations(V,2)}
    col=[[P.id(('col',u,i)) for i in range(5)] for u in V]
    cl=[]
    m=L[0]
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
    for A in Cs:
        for u in A: cl.append([e[u,s[u]]])

    hp={}
    if mode=='bothbad':
        for A in Cs:
            for u,v in product(A,A):
                h=hp[u,v]=P.id(('hp',u,v))
                if u==v:
                    cl.append([h])
                else:
                    w=s[u]
                    while w!=v:
                        # The three disjoint intervals s[u]..w, s[v]..u,
                        # s[w]..v concatenate to a spanning path of A.
                        cl.append([-e[u,s[w]],-e[w,s[v]],h])
                        w=s[w]
    for C,D in combinations(Cs,2):
        for A,B in ((C,D),(D,C)):
            for u,w in combinations(A,2):
                z=P.id(('twopath',u,w))
                for v in B:
                    # Oppositely directed two-step connections are forbidden:
                    # distinct intermediates give a four-segment Hamilton
                    # merge; the same intermediate gives a two-segment merge.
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
                            # One cycle is s[u]..w,s[u]. The bridge and
                            # s[w]..u form the other, improving sorted lengths.
                            cl.append([-k,-e[w,s[u]]])

    def good(A,B):
        for u,v in product(A,B):
            cl.append([-e[u,v],eq[tuple(sorted((s[u],p[v]))) ]])
    def bad(A,B,anchor):
        bs=[]
        for u,v in ([(A[0],B[0])] if anchor else product(A,B)):
            a,z=e[u,v],e[s[u],p[v]]
            # If p[v] -> s[u] instead, u -> v already gives a merge.
            if anchor:
                cl.extend([[a],[z]])
            else:
                b=P.id(('bad',u,v))
                cl.extend([[-b,a],[-b,z],[-a,-z,b]])
                bs.append(b)
        if not anchor: cl.append(bs)
    if mode=='bothbad':
        bad(Cs[0],Cs[1],True)
        bad(Cs[1],Cs[0],False)
    elif mode=='bothgood':
        good(Cs[0],Cs[1])
        good(Cs[1],Cs[0])
    else:
        for i,A in enumerate(Cs):
            B=Cs[(i+1)%3]
            bad(A,B,i==0)
            good(B,A)
        for u,v,w in product(*Cs):
            cl.extend([[-e[u,s[v]],-e[v,s[w]],-e[w,s[u]]],
                       [-e[u,s[w]],-e[w,s[v]],-e[v,s[u]]]])
    return cl,e,Cs

def hamilton(E,V):
    S=set(V)
    E={uv:z for uv,z in E.items() if uv[0] in S and uv[1] in S}
    cl=[]
    for u in V:
        for j in (0,1):
            hits=[z for uv,z in E.items() if uv[j]==u]
            cl.append(hits)
            cl.extend([-a,-b] for a,b in combinations(hits,2))
    with Solver(name='m22',bootstrap_with=cl) as so:
        while so.solve():
            M=set(so.get_model())
            f={u:v for (u,v),z in E.items() if z in M}
            left=set(V)
            pieces=[]
            while left:
                a=min(left)
                H=[]
                while a in left:
                    left.remove(a)
                    H.append(a)
                    a=f[a]
                pieces.append(H)
            if len(pieces)==1: return pieces[0]
            for H in pieces: so.add_clause([-E[u,f[u]] for u in H])
    return None

def exact(L,mode):
    cl,e,Cs=instance(L,mode)
    blockers=[]
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as so:
        while True:
            so.conf_budget(600000)
            sat=so.solve_limited()
            if sat is None: return 'pending',len(blockers),so.accum_stats()['conflicts']
            if sat is False:
                proof=so.get_proof()
                break
            M=set(so.get_model())
            E={uv:z for uv,z in e.items() if z in M}
            found=False
            for j in range(2,len(Cs)+1):
                for sub in combinations(Cs,j):
                    V=sum(sub,())
                    H=hamilton(E,V)
                    if H:
                        assert len(H)==len(set(H))==len(V) and set(H)==set(V)
                        block=[-e[u,v] for u,v in zip(H,H[1:]+H[:1])]
                        assert all(-a in M for a in block)
                        cl.append(block)
                        so.add_clause(block)
                        blockers.append(H)
                        found=True
                if found: break
            if not found: return 'model without merge',len(blockers),sorted(E)
    # Check every learned addition independently, ignoring deletions.
    # The only non-RUP additions to the base were explicitly checked cycles.
    digest=sha256(repr((L,mode,cl,blockers)).encode())
    adds=0
    with Solver(name='m22',bootstrap_with=cl) as ck:
        for line in proof:
            if line.startswith('d '): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-a for a in row])[0],(mode,L,adds,row)
            ck.add_clause(row)
            digest.update((line+'\n').encode())
            adds+=1
        assert not ck.propagate()[0],(mode,L,'no unit contradiction')
    return 'RUP',len(blockers),adds,digest.hexdigest()

start=monotonic()
print("python-sat",pysat.__version__,flush=True)
manifest=sha256()
total=Counter()
for mode,k in [('bothbad',2),('bothgood',2),('ring',3)]:
    counts=Counter()
    for i,L in enumerate(shapes(k)):
        # A directed triangle on sorted length labels has two possible senses.
        # Global arc reversal exchanges them, swaps successor/predecessor, and
        # preserves goodness after exchanging the endpoints of every arc.
        out=exact(L,mode)
        if out[0]!='RUP':
            print("NOT CERTIFIED",mode,L,str(out)[:1000],flush=True)
            raise SystemExit
        _,b,a,h=out
        counts.update(types=1,blockers=b,rup=a)
        manifest.update(f'{mode} {L} {h}\n'.encode())
        if (i+1)%40==0:
            print(mode,"completed",i+1,"elapsed",round(monotonic()-start,1),flush=True)
    total.update(counts)
    print(mode,dict(counts),flush=True)
print("complete ordering certificate",dict(total),"manifest SHA-256",manifest.hexdigest())
```
