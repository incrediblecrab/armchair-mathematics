```python
from itertools import combinations as C, permutations
from functools import lru_cache
from threading import Timer
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import shutil, subprocess, time, zlib, base64
from pysat.solvers import Solver

# Precisely specified pairs from the reconstructed catalog. A parallel group
# contains p on its projective line; unspecified same-color pairs are ordinary.
red = ((24,227),(76,148))
samples = [
    (22495,((5,10,48),(76,148,280,483))),
    (22496,((5,10,80),(76,148,280,483))),
    (22498,((5,80,136),(76,148,280,483))),
    (26100,((5,10,272),(243,396))),
    (26124,((6,9,288),(51,108,138,208,280,322,389)))]

def build(R,B):
    blocks=[tuple(range(8)),tuple(range(8,17))]
    groups=[]; cls={}; fin=[]; line={}
    for pts,(pars,long) in zip(blocks,(R,B)):
        def unpack(mask):
            return tuple(i for j,i in enumerate(pts) if mask>>j&1)
        P=list(map(unpack,pars))
        P.extend((i,) for i in pts if not any(i in T for T in P))
        for T in P:
            for i in T: cls[i]=len(groups)
            groups.append(T)
        F=list(map(unpack,long))
        F.extend((i,j) for i,j in C(pts,2) if cls[i]!=cls[j]
                 and not any(i in T and j in T for T in F))
        for T in F:
            for i,j in C(T,2): line[i,j]=line[j,i]=len(fin)
            fin.append(T)
    E=tuple(range(17))
    pool={}; clauses=set()
    def v(k):
        if k not in pool: pool[k]=len(pool)+1
        return pool[k]
    ONE=v("true"); clauses.add((ONE,))
    def add(*a):
        S=set(a)
        if ONE in S or any(-i in S for i in S): return
        S.discard(-ONE)
        clauses.add(tuple(sorted(S)))
    def amo(A):
        for i,j in C(A,2): add(-i,-j)
    def owner(l,x): return v(('o',l,x))
    cells={(r,b):[] for r in blocks[0] for b in blocks[1]}
    for l,T in enumerate(fin):
        D=blocks[int(T[0]<8)]
        A=[owner(l,x) for x in D]
        add(*A); amo(A)
        for x,u in zip(D,A):
            if sum(x in W for W in fin)+len(T)>len(blocks[int(x<8)]):
                add(-u)
            for y in T: cells[min(x,y),max(x,y)].append(u)
    for A in cells.values(): amo(A)
    for q in E:
        add(*(owner(l,q) for l,T in enumerate(fin) if (T[0]<8)!=(q<8)))

    # Total order of vertical columns; height order inside each column.
    def ordvar(tag,i,j):
        if i==j: return -ONE
        return v((tag,i,j)) if i<j else -v((tag,j,i))
    def total(tag,items):
        for i,j,k in C(items,3):
            a,b,c=(ordvar(tag,i,j),ordvar(tag,j,k),ordvar(tag,k,i))
            add(-a,-b,-c); add(a,b,c)
    K=tuple(range(len(groups)))
    total('X',K)
    for T in groups: total('Y',T)
    # Choose the vertical line at infinity immediately before this class
    # in the projective pencil at p. This does not fix a labeled orientation.
    first=max(K,key=lambda k:len(groups[k]))
    for k in K:
        if k!=first:add(ordvar('X',first,k))

    # Height labels interchangeable by literal transpositions of the skeleton
    # can be sorted independently inside each column.
    FS=set(fin)
    for T in groups:
        for i,j in C(T,2):
            def sw(x):return j if x==i else i if x==j else x
            if all(tuple(sorted(sw(x) for x in W)) in FS for W in fin):
                add(ordvar('Y',i,j))

    # chi is the sign of the affine determinant for an increasing-label
    # triple. It is don't-care on zero triples, but strict slope comparisons
    # below are BOTH false on a zero triple.
    def chi(q,i,j):
        A=(q,i,j)
        u=v(('chi',*sorted(A)))
        return -u if sum(a>b for a,b in C(A,2))%2 else u
    @lru_cache(None)
    def xor2(a,b):
        if a==b:return -ONE
        if a==-b:return ONE
        if abs(a)==ONE:return -b if a==ONE else b
        if abs(b)==ONE:return -a if b==ONE else a
        if a<0:return -xor2(-a,b)
        if b<0:return -xor2(a,-b)
        if a>b:return xor2(b,a)
        u=v(('xor',a,b))
        add(a,b,-u);add(-a,-b,-u);add(a,-b,u);add(-a,b,u)
        return u
    for q in E:
        others=[i for i in E if cls[i]!=cls[q]]
        # Fixed equal-slope groups at q are precisely its own-color finite
        # secants. Opposite points are individual labels before owner choices.
        lab={i:line[q,i] if (i<8)==(q<8) else len(fin)+i for i in others}
        Kq=tuple(sorted(set(lab.values())))
        def lt(a,b):
            return -ONE if a==b else v(('lt',q,a,b))
        for a,b in C(Kq,2): add(-lt(a,b),-lt(b,a))
        for a,b,c in permutations(Kq,3):
            # Transitivity of <=, where a<=b iff not(b<a).
            add(lt(b,a),lt(c,b),-lt(c,a))
        for i,j in C(others,2):
            a,b=lab[i],lab[j]
            if a==b:continue
            u,w=lt(a,b),lt(b,a)
            if (i<8)==(j<8)==(q<8):
                zero=-ONE
            elif (i<8)==(j<8):
                zero=-ONE if cls[i]==cls[j] else owner(line[i,j],q)
            else:
                h,k=(i,j) if (i<8)==(q<8) else (j,i)
                zero=owner(line[q,h],k)
            add(-zero,-u);add(-zero,-w);add(zero,u,w)
            side=ordvar('X',cls[q],cls[i])
            if cls[i]==cls[j]:
                # slope(qj)-slope(qi)=(y_j-y_i)/(x_i-x_q).
                pos=-xor2(side,ordvar('Y',i,j))
            else:
                sj=ordvar('X',cls[q],cls[j])
                pos=xor2(chi(q,i,j),xor2(side,sj))
            add(-u,pos);add(-w,-pos)
    return len(pool),sorted(clauses),pool,groups,fin

# Independent verifier on a SAT model: reconstruct every ordered determinant,
# including its zeros, and check all 18*C(17,4) three-term GP relations.
def verify(model,pool,groups,fin):
    M=set(model); E=range(18); p=17
    cls={i:k for k,T in enumerate(groups) for i in T}
    def order(tag,i,j):
        if i>j:return -order(tag,j,i)
        return 1 if pool[tag,i,j] in M else -1
    cover=[]
    for l,T in enumerate(fin):
        owners=[q for q in range(17) if ('o',l,q) in pool and pool['o',l,q] in M]
        assert len(owners)==1
        cover.append(T+(owners[0],))
    flats=[T+(p,) for T in groups]+cover
    @lru_cache(None)
    def ch(i,j,k):
        A=(i,j,k); s=(-1)**sum(x>y for x,y in C(A,2))
        a,b,c=sorted(A)
        if any(a in T and b in T and c in T for T in flats):return 0
        if c==p:
            # p=(0,1,0) gives det(a,b,p)=x_b-x_a.
            return s*order('X',cls[a],cls[b])
        if len({cls[a],cls[b],cls[c]})==3:
            return s*(1 if pool['chi',a,b,c] in M else -1)
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            if cls[x]==cls[y]:
                return -s*order('Y',x,y)*order('X',cls[x],cls[z])
        raise AssertionError(A)
    tested=0
    for q in E:
        for a,b,c,d in C([i for i in E if i!=q],4):
            t=(ch(q,a,b)*ch(q,c,d),-ch(q,a,c)*ch(q,b,d),ch(q,a,d)*ch(q,b,c))
            assert t==(0,0,0) or min(t)<0<max(t),(q,a,b,c,d,t)
            tested+=1
    return tested,cover

for j,B in samples:
    nv,F,pool,groups,fin=build(red,B)
    dimacs=(f'p cnf {nv} {len(F)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in F)).encode()
    print('pair',1130,j,'vars/clauses',nv,len(F),'CNF sha256',sha256(dimacs).hexdigest(),flush=True)
    t=time.monotonic()
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as so:
        timer=Timer(38,so.interrupt);timer.start()
        try: q=so.solve_limited(expect_interrupt=True)
        finally:timer.cancel()
        print('result',q,'seconds',round(time.monotonic()-t,2),'conflicts',so.accum_stats()['conflicts'],flush=True)
        if q is False:
            proof=('\n'.join(so.get_proof())+'\n').encode()
            with TemporaryDirectory() as d:
                f=Path(d)/'input.cnf';h=Path(d)/'proof.drat'
                f.write_bytes(dimacs);h.write_bytes(proof)
                if exe:=shutil.which('drat-trim'):
                    r=subprocess.run([exe,str(f),str(h)],capture_output=True,timeout=12)
                    print('DRAT verification',r.returncode,r.stdout[-180:],flush=True)
            blob=zlib.compress(proof,9)
            print('DRAT bytes/compressed/hash',len(proof),len(blob),sha256(proof).hexdigest(),flush=True)
            if len(blob)<=1500:print('proof-zlib-base64',base64.b64encode(blob).decode())
        elif q is True:
            print('verified GP count and cover',verify(so.get_model(),pool,groups,fin),flush=True)
```
