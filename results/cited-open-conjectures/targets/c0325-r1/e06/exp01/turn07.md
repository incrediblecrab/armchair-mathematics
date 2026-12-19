```python
from itertools import combinations as C
from time import monotonic
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from pysat.formula import IDPool
from pysat.solvers import Solver
import zlib, base64

# Cover a whole class of skeleton pairs at once. Take a six-point marked
# monochrome class G together with p as the line at infinity. Call its color
# red, even when it came from the nine-point block. In an allowable sweep of
# the remaining wires, the six directions of G are six distinguished layers.
#
# At EACH such layer every finite red wire switches with exactly one blue:
# the line from that red point to g in G must have exactly one blue owner.
# Each finite red wire also needs a switch with >=2 blues OFF these layers.
# If b is the blue population, each red therefore participates in at most
# b-6-1 off-anchor events. Every off-anchor event involves a finite red.
# Independent switches at unmarked directions can be separated; p-parallel
# pairs are exactly the pairs never switched during the open half-turn.

def universal(a,b,m=6):
    d=a-m
    R=tuple(range(d)); B=tuple(range(d,d+b)); W=R+B
    K=m+d*(b-m-1)
    pairs=list(C(W,2)); pool=IDPool()
    one=pool.id('constant'); F=[[one]]
    def add(*c):
        s=set(c)
        if one in s or any(-i in s for i in s):return
        s.discard(-one);F.append(sorted(s))
    def amo(A):
        for x,y in C(A,2):add(-x,-y)
    def conj(key,A):
        u=pool.id(key)
        for x in A:add(-u,x)
        add(u,*(-x for x in A))
        return u
    def parity(u,v,key):
        if u==one:return -v
        if u==-one:return v
        if v==one:return -u
        if v==-one:return u
        z=pool.id(key)
        add(u,v,-z);add(-u,-v,-z);add(-u,v,z);add(u,-v,z)
        return z

    A=[None]+[pool.id(('anchor',t)) for t in range(1,K+1)]
    from pysat.card import CardEnc,EncType
    F.extend(CardEnc.equals(A[1:],m,vpool=pool,encoding=EncType.seqcounter).clauses)
    hit={};by={};order={};parallel={}
    def at(i,j,t):return hit[min(i,j),max(i,j),t]
    for i,j in pairs:
        mixed=(i<d)!=(j<d)
        # Within each color name the wires in their initial order.
        start=pool.id(('start',i,j)) if mixed else one
        by[i,j,0]=-one
        parallel[i,j]=-one if mixed else pool.id(('p-parallel',i,j))
        for t in range(1,K+1):
            prev=by[i,j,t-1]
            now=by[i,j,t]=pool.id(('by',i,j,t)) if t<K else -parallel[i,j]
            h=hit[i,j,t]=pool.id(('cross',i,j,t))
            add(-prev,now);add(-h,-prev);add(-h,now);add(prev,-now,h)
        for t in range(K+1):
            order[i,j,t]=parity(start,by[i,j,t],('order',i,j,t))
    for i,j,k in C(W,3):
        for t in range(K+1):
            x,y,z=order[i,j,t],order[j,k,t],order[i,k,t]
            add(-x,-y,z);add(x,y,-z)
        # Simultaneous crossing and p-parallelism are equivalence relations.
        triples=[(parallel[i,j],parallel[j,k],parallel[i,k])]
        triples.extend((at(i,j,t),at(j,k,t),at(i,k,t)) for t in range(1,K+1))
        for x,y,z in triples:
            add(-x,-y,z);add(-x,-z,y);add(-y,-z,x)

    blue_unsafe={x:[] for x in B}; red_unsafe={x:[] for x in R}
    for t in range(1,K+1):
        H=A[t]
        for r in R:
            U=[at(r,x,t) for x in B]
            add(-H,*U)
            for x,y in C(U,2):add(-H,-x,-y)
            for x,y in C(B,2):
                bad=conj(('redbad',r,x,y,t),(at(r,x,t),at(r,y,t)))
                red_unsafe[r].append(bad)
        for x in B:
            U=[at(r,x,t) for r in R]
            for r,u in zip(R,U):
                blue_unsafe[x].append(conj(('blue-at-anchor',x,r,t),(H,u)))
            for r,s in C(R,2):
                blue_unsafe[x].append(conj(('blue-at-red-pair',x,r,s,t),
                                            (at(r,x,t),at(s,x,t))))
        # At a marked layer g itself must be unsafe. No finite red can occur
        # in a block with two blues there, by the exact-one constraint above.
        add(-H,*(at(x,y,t) for x,y in C(B,2)))
        for x,y in C(B,2):
            # Away from G a blue crossing needs one finite red owner.
            add(-at(x,y,t),H,*(at(r,x,t) for r in R))
            for r,s in C(R,2):
                add(-at(x,y,t),-at(r,x,t),-at(s,x,t))
        for r,s in C(R,2):
            add(-at(r,s,t),*(at(r,x,t) for x in B))
        # All non-anchor events can be scheduled separately. In the tight
        # b=m+2 case each finite red has exactly one such event: one red and
        # precisely two blue wires. There are exactly d non-anchor layers.
        active=[pool.id(('red-active',r,t)) for r in R]
        for r,u in zip(R,active):
            U=[at(r,x,t) for x in B]
            for x in U:add(-x,u)
            add(-u,*U)
            if b==m+2:
                for x in U:add(H,-u,-x,*(v for v in U if v!=x))
                for x,y,z in C(U,3):add(H,-x,-y,-z)
        if b==m+2:
            add(H,*active)
            for u,v in C(active,2):add(H,-u,-v)
        else:
            # Distinct active reds at an unmarked layer must be in the same
            # crossing block. Empty padding layers are allowed.
            for (r,u),(s,v) in C(list(zip(R,active)),2):
                add(H,-u,-v,at(r,s,t))
    for D in (red_unsafe,blue_unsafe):
        for U in D.values():add(*U)

    # The initial and final permutations plus p-parallel equivalence force
    # every p-class to be an interval in the initial permutation.
    # Reverse the complete transverse order and relabel within each color if
    # necessary so the first red-blue word is lexicographically <= its reverse.
    # Use only the immediate consequence: if the first wire is blue, the
    # last one must also be blue (take R<B).
    first_blue=pool.id(('first-blue',))
    u=order[0,d,0];v=order[d-1,d+b-1,0]
    add(u,v)
    return pool.top,F,(K,A,R,B,order,hit,parallel)

def witness(M,data):
    K,A,R,B,O,H,P=data; W=R+B
    orders=[]
    for t in range(K+1):
        rank={i:0 for i in W}
        for i,j in C(W,2):
            if O[i,j,t] in M:rank[j]+=1
            else:rank[i]+=1
        assert sorted(rank.values())==list(range(len(W)))
        orders.append(sorted(W,key=rank.get))
    layers=[]
    for t in range(1,K+1):
        blocks=[];used=set()
        for i in orders[t-1]:
            if i in used:continue
            block=[x for x in orders[t-1] if x==i or H[min(x,i),max(x,i),t] in M]
            used.update(block)
            if len(block)>1:blocks.append(block)
        new=orders[t-1].copy()
        for L in blocks:
            k=new.index(L[0]); assert new[k:k+len(L)]==L
            new[k:k+len(L)]=L[::-1]
        assert new==orders[t]
        layers.append((int(A[t] in M),blocks))
    return orders[0],layers,[ij for ij,u in P.items() if u in M]

for a,b in [(9,8),(8,9)]:
    nv,F,data=universal(a,b)
    K,A,*_=data
    raw=(f'p cnf {nv} {len(F)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in F)).encode()
    print('universal class',a,b,'G=6','layers',K,'vars/clauses',nv,len(F),
          'sha256',sha256(raw).hexdigest(),flush=True)
    # First batch: stratify by whether the first layer is a G direction.
    # Do not count a conflict-budget interruption as an exclusion.
    for sign in [1,-1]:
        t0=monotonic()
        with Solver(name='cadical195',bootstrap_with=F) as s:
            s.add_clause([sign*A[1]])
            s.conf_budget(180000)
            res=s.solve_limited()
            print('first-anchor',sign>0,'result',res,'conflicts',s.accum_stats()['conflicts'],
                  'sec',round(monotonic()-t0,2),flush=True)
            if res:
                print('exact allowable word',witness(set(s.get_model()),data),flush=True)
            elif res is False and s.accum_stats()['conflicts']<10000:
                with Solver(name='g4',bootstrap_with=F+[[sign*A[1]]],with_proof=True) as p:
                    p.conf_budget(40000)
                    if p.solve_limited() is False:
                        proof=('\n'.join(p.get_proof())+'\n').encode()
                        comp=zlib.compress(proof,9)
                        print('DRAT bytes/hash',len(proof),sha256(proof).hexdigest(),flush=True)
                        if len(comp)<2500:print('proof-zlib',base64.b64encode(comp).decode())
```
