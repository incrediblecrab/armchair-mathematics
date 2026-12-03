```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Regenerate the branches: no files from another run are required.
def longest(B):
    m,n,_ = B.shape
    L = np.ones((m,n),np.int8)
    Q = L.copy()
    for d in range(1,n):
        i = np.arange(n-d)
        j = i+d
        l = B[:,i,j]*(1+Q[:,j])
        q = B[:,i,j]*(1+L[:,i])
        L[:,i] = np.maximum(L[:,i],l)
        Q[:,j] = np.maximum(Q[:,j],q)
    return L.max(axis=1)

W = np.array([sum(1<<i for i in c) for c in combinations(range(16),8)
              if all(t<=2*j for j,t in enumerate(c))])
assert len(W)==1430
B = np.zeros((len(W),17,17),bool)
for i,j in combinations(range(1,17),2):
    B[:,i,j] = B[:,j,i] = ~(((W>>(i-1))&1).astype(bool) & ~((W>>(j-1))&1).astype(bool))
branches = []
for a in range(17):
    O = (np.arange(17)+a)%17
    b = B[:,O][:,:,O]
    ix = np.flatnonzero(longest(b)<9)
    b = b[ix]
    states = [[] for _ in ix]
    for g in range(18):
        h = O[(g-1)%17]
        old = np.arange(17)+(np.arange(17)>=g)
        bx = np.zeros((len(ix),18,18),bool)
        bx[:,old[:,None],old] = b
        for s in (0,1):
            allow = (O!=0) & ((O<=h) if not s else (O>h))
            bx[:,g,old] = bx[:,old,g] = ~allow
            for t in np.flatnonzero(longest(bx)<9):
                states[t].append((g,s,int(h)))
    branches.extend((int(W[k]),a,st) for k,st in zip(ix,states))
assert (len(branches),sum(len(s) for _,_,s in branches))==(354,3375)

def neg(x):
    return not x if type(x) is bool else -x

def solve_branch(w,a,states,budget):
    pool = IDPool()
    at = pool.id
    C = []
    def add(*xs):
        if not any(x is True for x in xs):
            C.append([x for x in xs if x is not False])
    O = [(i+a)%17 for i in range(17)]   # vertex IDs, in linear base order
    idx = {i:j for j,i in enumerate(O)}
    base = range(17)
    xs = range(17,28)                   # outsiders, in increasing order
    pairs = list(combinations(range(28),2))
    E = {(i,j):at() for i,j in pairs}
    def e(i,j): return E[min(i,j),max(i,j)]
    fixed = {}
    for i,j in combinations(base,2):
        if i==0: fixed[i,j]=True
        elif not ((w>>(i-1))&1 and not (w>>(j-1))&1):
            fixed[i,j]=False
    fixed.update({(0,x):False for x in xs})
    for ij,b in fixed.items(): add(E[ij] if b else -E[ij])
    def edge(i,j):
        ij=min(i,j),max(i,j)
        return fixed.get(ij,E[ij])

    # Slot indicators and cumulative comparisons. No actual order
    # relation is guessed for two base vertices or for two outsiders.
    gaps=sorted({g for g,s,h in states})
    Z={}; before={}
    for x in xs:
        z=[at() for _ in states]
        Z[x]=z
        add(*z)
        for u,v in combinations(z,2): add(-u,-v)
        prefix={}
        for g in gaps[:-1]:
            q=at()
            for u,st in zip(z,states):
                add(-u,q if st[0]<=g else -q)
            prefix[g]=q
        for t,b in enumerate(O):
            eligible=[g for g in gaps if g<=t]
            before[x,b]=False if not eligible else (
                True if len(eligible)==len(gaps) else prefix[eligible[-1]])
            if x>17: add(neg(before[x,b]),before[x-1,b])
        for u,(g,s,h) in zip(z,states):
            for b in range(1,17):
                if not ((b<=h) if s==0 else (b>h)):
                    add(-u,-e(x,b))
    def lt(i,j):
        if i<17 and j<17: return idx[i]<idx[j]
        if i>=17 and j>=17: return i<j
        if i>=17: return before[i,j]
        return neg(before[j,i])

    # Base and one-outsider AP9 short hitting clauses. Encode the
    # actual AP vertex order, never the reversed AP.
    sq = (0,8,1,7,2,6,3,5,4)
    short=0
    cand_base=list(combinations(O,9))
    def minimal(sets):
        acc=set()
        for c in sorted(sets,key=lambda u:(len(u),u)):
            if not any(t in acc for k in range(len(c)) for t in combinations(c,k)):
                acc.add(c)
        return acc
    def hits(vertices, mask, nout):
        tmp=set()
        for st in vertices:
            possible=[]
            for r,t in zip(sq,sq[1:]):
                i,j=sorted((st[r],st[t]))
                if j==17:
                    if i==0 or not mask[i]: continue
                    possible.append(1000+i)
                elif (i,j) in fixed:
                    if fixed[i,j]: break
                else:
                    possible.append(E[i,j])
            else:
                if len(possible)<=3 and (not nout or any(i>=1000 for i in possible)):
                    tmp.add(tuple(sorted(possible)))
        return minimal(tmp)
    for c in hits(cand_base,None,False):
        add(*c); short+=1
    for t,(g,s,h) in enumerate(states):
        order=O[:g]+[17]+O[g:]
        vertices=(st for st in combinations(order,9) if 17 in st)
        mask=[False]+[((b<=h) if s==0 else (b>h)) for b in range(1,17)]
        for c in hits(vertices,mask,True):
            for x in xs:
                add(-Z[x][t],*(i if i<1000 else e(i-1000,x) for i in c))
            short+=1

    # For every diagonal, all red common neighbours must belong to
    # the same open arc. This is equivalent to forbidding red MC4.
    D={ij:at() for ij in pairs}
    def d(i,j): return D[min(i,j),max(i,j)]
    # P_m is for exact extreme endpoints, left-start for odd m and
    # right-start for even m. P_2 is blue and P_9 must be false.
    P = [{},{}]
    for m in range(2,10):
        p={}
        for i,j in pairs:
            r=edge(i,j)
            p[i,j]=(neg(r) if m==2 else False if m==9 or r is True else at())
        P.append(p)
    for trio in combinations(range(28),3):
        for i,k,j in permutations(trio):
            u,v=lt(i,k),lt(k,j)
            if u is False or v is False: continue
            g=(neg(u),neg(v))
            l,r,b=edge(i,k),edge(k,j),edge(i,j)
            add(*g,neg(l),neg(r),d(i,j))
            add(*g,neg(l),neg(b),-d(k,j))
            add(*g,neg(r),neg(b),-d(i,k))
            if b is True: continue
            outer=(min(i,j),max(i,j))
            ik=(min(i,k),max(i,k))
            kj=(min(k,j),max(k,j))
            for m in range(3,10):
                prev=P[m-1][kj if m%2 else ik]
                add(*g,b,neg(prev),P[m][outer])

    # Exact unary degrees via bidirectional totalizers. The global
    # truncated totalizer only needs the forward implication.
    def merge(A,B,cap,full):
        Y=[at() for _ in range(min(len(A)+len(B),cap))]
        for i in range(len(A)+1):
            for j in range(len(B)+1):
                if 1<=i+j<=len(Y):
                    add(neg(A[i-1]) if i else False,neg(B[j-1]) if j else False,Y[i+j-1])
                if full and i+j<len(Y):
                    add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-Y[i+j])
        return Y
    def total(G,cap,full):
        while len(G)>1:
            G=[merge(G[i],G[i+1],cap,full) if i+1<len(G) else G[i] for i in range(0,len(G),2)]
        return G[0]
    deficits=[]
    for i in range(1,28):
        inc=[edge(i,j) for j in range(28) if j!=i]
        sure=sum(x is True for x in inc)
        U=total([[x] for x in inc if type(x) is not bool],17-sure,True)
        U=[True]*sure+U
        if len(U)>16: add(neg(U[16]))
        U=(U+[False]*16)[:16]
        add(neg(lt(i,0)),neg(U[15]))
        deficits.append([neg(z) for z in reversed(U)])
    deficit=total(deficits,29,False)
    add(-deficit[28])

    # Enforce existence, not a preselected choice, of a perfect red matching.
    Ss=[i for i in range(1,17) if (w>>(i-1))&1]
    Ts=[i for i in range(1,17) if i not in Ss]
    M={(i,j):at() for i in Ss for j in Ts if i<j}
    for (i,j),m in M.items(): add(-m,e(i,j))
    for b in Ss+Ts:
        choices=[m for ij,m in M.items() if b in ij]
        add(*choices)
        for l,r in combinations(choices,2): add(-l,-r)

    with Solver(name='cadical195',bootstrap_with=C) as solver:
        solver.conf_budget(budget)
        ans=solver.solve_limited()
        if ans is True:
            yes=set(z for z in solver.get_model() if z>0)
            seq=[]
            for g in range(18):
                seq.extend(x for x in xs if any(z in yes and st[0]==g for z,st in zip(Z[x],states)))
                if g<17: seq.append(O[g])
            assert len(set(seq))==28
            R=np.triu([[int(e(seq[i],seq[j]) in yes) if i<j else 0 for j in range(28)]
                       for i in range(28)],1)
            Bc=np.triu(1-R,1)
            red=int((R*(R@R@R)).sum())
            L=Bc.copy(); Q=Bc.copy()
            for m in range(3,10):
                LL=np.zeros_like(L); QQ=np.zeros_like(Q)
                for i,j in pairs:
                    LL[i,j]=Bc[i,j]*Q[i+1:j,j].sum()
                    QQ[i,j]=Bc[i,j]*L[i,i+1:j].sum()
                L,Q=LL,QQ
            rows=[format(sum(int(R[i,j])<<(j-i-1) for j in range(i+1,28)),'x') for i in range(28)]
            print("WITNESS counts, red edges, rows",red,int(L.sum()),int(R.sum()),' '.join(rows),flush=True)
            assert red==int(L.sum())==0
        return ans,solver.accum_stats()['conflicts'],len(C),short

branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
print("arc-state distribution",sorted(Counter(len(st) for _,_,st in branches).items()),flush=True)
start=monotonic()
for n in (0,88,177,265,353,1,2,3,4,5,6,7,8,9,10,11):
    if monotonic()-start>242: break
    w,a,st=branches[n]
    t=monotonic()
    ans,conf,ncl,nshort=solve_branch(w,a,st,9000)
    print("index,word,first,states,result,conflicts,clauses,short,sec:",
          n,hex(w),a,len(st),ans,conf,ncl,nshort,round(monotonic()-t,2),flush=True)
    if ans is True: break
```
