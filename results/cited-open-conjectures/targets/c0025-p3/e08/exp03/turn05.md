```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from collections import Counter, deque
from itertools import product
from math import comb, lcm, prod
import random, time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Reconstruct the ambient graphs, not just the two H-sets. Then compute
# ambient class sizes by centralizers of actual permutations.
dt = np.int16
start = time.monotonic()

def orbit(seed, ops, cap):
    pts, idx, rows = [seed], {seed:0}, [[] for g in ops]
    for v in pts:
        for i,g in enumerate(ops):
            w=g(v)
            if w not in idx:
                assert len(pts)<cap
                idx[w]=len(pts); pts.append(w)
            rows[i].append(idx[w])
    assert len(pts)==cap
    return pts,np.array(rows,dtype=dt)

def ree():
    A=((2,-1,0,0),(-1,2,-1,0),(0,-2,2,-1),(0,0,-1,2))
    E=[tuple(int(i==j) for j in range(4)) for i in range(4)]
    def dot(u,v):return sum(i*j for i,j in zip(u,v))
    def add(u,v,k=1):return tuple(i+k*j for i,j in zip(u,v))
    R=set(E); todo=deque(E)
    while todo:
        b=todo.popleft()
        for i in range(4):
            w=add(b,E[i],-dot(A[i],b))
            if w not in R:R.add(w);todo.append(w)
    R=sorted(R); pos={r:i for i,r in enumerate(R)}
    def x(a):
        lens=(2,2,1,1); d=sum(a[i]*lens[i]*dot(A[i],a) for i in range(4))//2
        C=[1<<i for i in range(52)]
        for j,b in enumerate(R):
            if b==tuple(-i for i in a):
                C[j]^=(1<<pos[a])|sum(1<<(48+i) for i in range(4) if (a[i]*lens[i]//d)%2)
            elif b!=a:
                k=0
                while add(b,a,-k-1) in pos:k+=1
                m=1
                while add(b,a,m) in pos:
                    if comb(k+m,m)%2:C[j]^=1<<pos[add(b,a,m)]
                    m+=1
        for i in range(4):
            if dot(A[i],a)%2:C[48+i]^=1<<pos[a]
        return C
    def act(C,v):
        w=0
        while v:
            bit=v&-v;w^=C[bit.bit_length()-1];v-=bit
        return w
    def mul(*M):
        C=[1<<i for i in range(52)]
        for g in M:C=[act(g,v) for v in C]
        return C
    X=[x(e) for e in E]
    S=[mul(u,x(tuple(-s for s in a)),u) for a,u in zip(E,X)]
    C=[mul(S[0],S[3]),mul(S[1],S[2],S[1],S[2]),mul(X[0],X[3]),
       mul(X[1],X[2],x(add(E[1],E[2])))]
    return orbit(1<<pos[(2,3,4,2)],[lambda v,M=M:act(M,v) for M in C],1755)[1]

def g24():
    M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    def norm(v):return tuple(M[(0,1,3,2)[next(a for a in v if a)]][a] for a in v)
    def root(v,t,s):
        w=list(v)
        if s:
            w[0]^=M[M[t][t]][v[3]];w[5]^=M[t][v[1]];w[4]^=M[t][v[2]]
        else:w[0]^=M[t][v[1]];w[4]^=M[t][v[3]]
        return norm(w)
    ops=[lambda v:norm((v[1],v[2],v[0],v[4],v[5],v[3])),lambda v:norm(v[3:]+v[:3])]
    ops += [lambda v,t=t,s=s:root(v,t,s) for s in (0,1) for t in (1,2)]
    pts,P=orbit((1,0,0,0,0,0),ops,1365);idx={v:i for i,v in enumerate(pts)}
    line=tuple(sorted({idx[norm((a,0,0,0,b,0))] for a,b in product(range(4),repeat=2) if a or b}))
    return P,orbit(line,[lambda L,g=g:tuple(sorted(int(g[j]) for j in L)) for g in P],1365)[1]

def cycles(p):
    seen=bytearray(len(p)); cs=[]
    for i in range(len(p)):
        if not seen[i]:
            c=[]
            while not seen[i]:seen[i]=1;c.append(i);i=int(p[i])
            cs.append(c)
    return cs

def components(gs):
    n=len(gs[0]); cols=np.asarray(gs).T.copy()
    mat=csr_matrix((np.ones(cols.size,dtype=np.int8),cols.ravel(),
                    np.arange(0,cols.size+1,len(gs),dtype=np.int32)),shape=(n,n))
    return connected_components(mat,directed=False)[1]

def inv(p):
    v=np.empty_like(p);v[p]=np.arange(len(p),dtype=dt);return v

def Hgens(ru):
    if ru:P=L=ree()
    else:P,L=g24()
    n=len(P[0]); I=np.arange(n,dtype=dt)
    rng=random.Random(31057);pool=list(P.copy())+[inv(g) for g in P]
    def randg():
        for _ in range(12):
            i,j=rng.sample(range(len(pool)),2)
            pool[i]=pool[i][pool[j]] if rng.randrange(2) else pool[j][pool[i]]
        return pool[rng.randrange(len(pool))]
    stocks=[[],[]]
    for _ in range(1000):
        c=cycles(randg()); o=lcm(*(len(z) for z in c))
        for r,S in zip((13 if ru else 7,5),stocks):
            if o%r==0 and len(S)<35:
                g=I.copy()
                for z in c:
                    s=(o//r)%len(z)
                    if s:g[z]=z[s:]+z[:s]
                S.append(g)
        if all(len(S)==35 for S in stocks):break
    for attempt in range(1,677 if ru else 41):
        a=rng.choice(stocks[0]); b0=rng.choice(stocks[1]);u=randg();b=inv(u)[b0[u]]
    assert PermutationGroup(Permutation(a.tolist()),Permutation(b.tolist())).order()==(7800 if ru else 604800)
    lab=components([a,b]); c=np.bincount(lab)
    seed=np.flatnonzero(lab==np.flatnonzero(c==(975 if ru else 525))[0]).astype(dt).tobytes()
    _,S=orbit(seed,[lambda s,g=g:np.sort(g[np.frombuffer(s,dtype=dt)]).tobytes() for g in P],2304 if ru else 416)
    return list(np.column_stack((np.zeros(len(P),dtype=dt),L+1,S+n+1))),n

rng=random.Random(41411)
def trans(gs,b):
    I=np.arange(len(gs[0]),dtype=dt); ps=[b]; ts=[I]
    loc=np.full(len(I),-1,dtype=dt);loc[b]=0
    for i,x in enumerate(ps):
        for g in gs:
            y=int(g[x])
            if loc[y]<0:loc[y]=len(ps);ps.append(y);ts.append(g[ts[i]])
    T=np.stack(ts);V=np.empty_like(T)
    for i,t in enumerate(T):V[i,t]=I
    return (b,np.array(ps,dtype=dt),loc,T,V)

def schreier(gs,d):
    b,ps,loc,T,V=d; out=[]
    for _ in range(300):
        i=rng.randrange(len(T));g=rng.choice(gs);s=V[loc[g[ps[i]]]][g[T[i]]]
        if np.any(s!=T[0]):out.append(s)
        if len(out)==12:break
    return out

def chain(gs,order,priority=()):
    if order==1:return []
    if not gs:return None
    I=np.arange(len(gs[0]),dtype=dt)
    b=next((x for x in priority if any(g[x]!=x for g in gs)),None)
    if b is None:b=int(np.flatnonzero(gs[0]!=I)[0])
    d=trans(gs,b);k=len(d[1])
    if order%k: return None
    if k==order:return [d]
    for _ in range(3):
        ch=chain(schreier(gs,d),order//k,priority)
        if ch is not None:return [d]+ch
    return None

def unions(parts,goal):
    if goal==0:yield [];return
    if not parts or sum(map(len,parts))<goal:return
    a,*rest=parts
    yield from unions(rest,goal)
    if len(a)<=goal:
        for sub in unions(rest,goal-len(a)):yield [a]+sub

def graph_iso(A,J,b,deadline):
    n=len(A);cols=np.zeros((n,2),dtype=np.int32)
    cols[0]=(1,2);cols[b]=(2,1)
    def search(C):
        if time.monotonic()>deadline:raise TimeoutError("graph isomorphism")
        rg=np.random.default_rng(411)
        while True:
            k=int(C.max())+1
            W=rg.integers(0,1024,size=(k,2),dtype=np.int32)
            weights=np.concatenate([W[C[:,i]] for i in range(2)],axis=1).astype(np.float32)
            v=(J@weights).astype(np.int64)
            key=(C.astype(np.int64)<<42)|(v[:,::2]<<21)|v[:,1::2]
            _,ids=np.unique(key,return_inverse=True); C=ids.reshape(n,2)
            c=np.bincount(C[:,0],minlength=int(C.max())+1)
            if not np.array_equal(c,np.bincount(C[:,1],minlength=len(c))):return None
            if len(c)==n:
                g=np.argsort(C[:,1])[C[:,0]].astype(dt)
                if np.array_equal(A,A[np.ix_(g,g)]):return g
                return None
            if k==len(c):break
        j=int(np.argmin(np.where(c>1,c,n+1)))
        x=np.flatnonzero(C[:,0]==j)[0]
        for y in np.flatnonzero(C[:,1]==j):
            V=C.copy();V[x,0]=len(c);V[y,1]=len(c)
            g=search(V)
            if g is not None:return g
        return None
    return search(cols)

def standard(ru,deadline):
    gs,m=Hgens(ru);n=len(gs[0]); I=np.arange(n,dtype=dt)
    H=35942400 if ru else 251596800
    k,lam,mu=(1755,730,780) if ru else (416,100,96)
    adj,non=(1,m+1) if ru else (m+1,1)
    sides={b:trans(gs,b) for b in (adj,non)}
    subs={}; rows={}
    for b in (adj,non):
        d=sides[b]; size=H//len(d[1])
        for _ in range(8):
            kg=schreier(gs,d); ch=chain(kg,size)
            if ch is not None:break
        assert ch is not None
        subs[b]=(kg,ch,size)
        lab=components(kg)
        parts=[np.flatnonzero(lab==i) for i in np.unique(lab)]
        a=[s for s in parts if s[0] in set(sides[adj][1].tolist()) and s[0]!=b]
        o=[s for s in parts if s[0] in set(sides[non][1].tolist()) and s[0]!=b]
        na=lam if b==adj else mu
        rows[b]=[]
        for U,V in product(unions(a,na),unions(o,k-na-int(b==adj))):
            row=np.zeros(n,dtype=np.uint8);row[0]=int(b==adj)
            for s in U+V:row[s]=1
            rows[b].append(row)
    for ra,rn in product(rows[adj],rows[non]):
        A=np.zeros((n,n),dtype=np.uint8);A[0,sides[adj][1]]=1
        for b,row in ((adj,ra),(non,rn)):A[sides[b][1]]=row[sides[b][4]]
        if not np.array_equal(A,A.T):continue
        if not all(np.array_equal(A[:,A[b]!=0].sum(axis=1),
                    np.where(I==b,k,np.where(A[b]!=0,lam,mu))) for b in (0,adj,non)):continue
        J=A.astype(np.float32); g=graph_iso(A,J,adj,deadline)
        if g is None:continue
        gi=inv(g); extra=next(g[h[gi]] for h in gs if g[h[gi[0]]]!=0)
        G=gs+[extra]; top=trans(G,0)
        assert len(top[1])==n
        hchain=[sides[adj]]+subs[adj][1]
        assert prod(len(d[1]) for d in hchain)==H
        # Every ambient Schreier generator fixing 0 sifts into H.
        for u,t in zip(top[1],top[3]):
            for h in G:
                s=top[4][top[2][h[u]]][h[t]]
                for b,ps,loc,T,V in hchain:
                    j=loc[s[b]];assert j>=0;s=V[j][s]
                assert np.array_equal(s,I)
        print("AMBIENT",("Ru" if ru else "Suz"),"order",n*H,"SRG",(n,k,lam,mu),
              "stabilizer chain",[n]+[len(d[1]) for d in hchain],flush=True)
        return G,top,sides,subs,A,J,n*H
    raise AssertionError("no vertex-transitive orbital graph")

def class_test(name,ctx,known,deadline):
    G,top,sides,subs,A,J,N=ctx;n=len(A);I=np.arange(n,dtype=dt)
    pool=G.copy()+[inv(g) for g in G]
    def sample():
        for _ in range(14):
            i,j=rng.sample(range(len(pool)),2);pool[i]=pool[i][pool[j]]
        return rng.choice(pool)
    def info(p):
        cs=cycles(p); o=lcm(*(len(c) for c in cs))
        ell=np.empty(n,dtype=dt)
        for c in cs:ell[c]=len(c)
        key=ell.astype(np.int64);v=I
        for _ in range(o//2):
            v=p[v];key=key*2+A[I,v]
        vals,C,cnt=np.unique(key,return_inverse=True,return_counts=True)
        # Deterministic invariant partition under the centralizer.
        R=np.random.default_rng(149)
        sig=[(tuple(vals),tuple(cnt))]
        for _ in range(5):
            W=R.integers(0,1024,size=(len(cnt),2)).astype(np.float32)
            v=(J@W[C]).astype(np.int64)
            key=(C.astype(np.int64)<<42)|(v[:,0]<<21)|v[:,1]
            vals,B,h=np.unique(key,return_inverse=True,return_counts=True)
            sig.append((tuple(vals),tuple(h)))
            C=B
            if len(h)==len(cnt):cnt=h;break
            cnt=h
        return o,C,cnt,tuple(sig)
    mass=Counter(); reps={}; rows=[(1,1,n)];mass[n]=1
    def prepare(p,C,cnt):
        r=min(np.flatnonzero(p!=I),key=lambda x:(cnt[C[x]],int(x)))
        t=top[3][top[2][r]];v=inv(t);s=v[p[t]];z=int(s[0])
        b=next(b for b,d in sides.items() if d[2][z]>=0)
        w=sides[b][3][sides[b][2][z]];u=t[w];p=inv(u)[p[u]];C=C[u]
        assert p[0]==b
        priority=[]
        for c in cycles(p):
            if 0 in c:priority.extend(c);break
        kg,ch,size=subs[b]
        ch=chain(kg,size,priority)
        assert ch is not None
        ds=[top,sides[b]]+ch; cs=cycles(p); cv={}
        for c in cs:
            if any(d[0] in c for d in ds):
                for i,x in enumerate(c):
                    if any(d[0]==x for d in ds):cv[x]=np.array(c[i:]+c[:i],dtype=dt)
        return p,C,ds,cv
    def solve(rep,q,D,central):
        p,C,ds,cv=rep
        def extend(i,u,src,dst,want=None):
            if time.monotonic()>deadline:raise TimeoutError("class search")
            if i==len(ds):return u if np.array_equal(u[p],q[u]) else None
            b,ps,loc,T,V=ds[i]; c=cv[b];dest=u[ps]
            mask=(D[dest]==C[b])
            if want is not None:mask&=(dest==want)
            if len(src):
                if np.any(src==b):mask&=(dest==dst[np.flatnonzero(src==b)[0]])
                else:
                    for x,y in zip(src,dst):mask&=(A[b,x]==A[dest,y])
            for j in np.flatnonzero(mask):
                y=dest[j]
                if len(src) and np.any(src==b):ss,tt=src,dst
                else:
                    w=[y]
                    for _ in range(1,len(c)):w.append(q[w[-1]])
                    w=np.array(w,dtype=dt)
                    if q[w[-1]]!=y or not np.array_equal(C[c],D[w]):continue
                    if not np.array_equal(A[np.ix_(c,src)],A[np.ix_(w,dst)]):continue
                    ss=np.concatenate((src,c));tt=np.concatenate((dst,w))
                v=extend(i+1,u[T[j]],ss,tt)
                if v is not None:return v
            return None
        empty=np.empty(0,dtype=dt)
        if not central:return extend(0,I,empty,empty) is not None
        order=1;gens=[]
        for i in reversed(range(len(ds))):
            b,ps,loc,T,V=ds[i]
            marked=np.unique(np.concatenate([cv[d[0]] for d in ds[:i]])) if i else empty
            if b in marked:continue
            mask=C[ps]==C[b]
            for x in marked:mask&=(A[b,x]==A[ps,x])
            possible=ps[mask];reached={b}
            for y in possible:
                if int(y) in reached:continue
                g=extend(i,I,marked,marked,int(y))
                if g is None:continue
                gens.append(g)
                queue=[b];reached={b}
                for v in queue:
                    for h in gens:
                        z=int(h[v])
                        if z not in reached:reached.add(z);queue.append(z)
            order*=len(reached)
        assert N%order==0
        return order
    rounds=0
    try:
        while time.monotonic()<deadline and sum(mass.values())<N:
            p=sample(); cs=cycles(p);o=lcm(*(len(c) for c in cs)); w=I
            for j in range(1,o):
                w=p[w];f=int(np.count_nonzero(w==I))
                if mass[f]==known.get(f,0):continue
                e,C,cnt,sig=info(w);key=(e,f,sig)
                if any(solve(rep,w,C,False) for rep in reps.get(key,())):continue
                rep=prepare(w,C,cnt)
                cen=solve(rep,rep[0],rep[1],True);sz=N//cen
                rows.append((e,sz,f));reps.setdefault(key,[]).append(rep)
                mass[f]+=sz
                assert mass[f]<=known[f],("excess mass",e,sz,f)
                print("CLASS",name,"ord,size,f",rows[-1],flush=True)
            rounds+=1
    except TimeoutError:
        pass
    print("CLASS TOTAL",name,len(rows),sum(mass.values()),"/",N,
          "zero mass",mass[0],"/",known[0],"residual by f",
          {f:a-mass[f] for f,a in known.items() if a!=mass[f]},flush=True)

for name,ru,known,limit in [
    ("Ru",True,{0:83594796480,2:55026316800,4:5228874000,6:1520064000,8:285012000,
                10:213484544,20:38001600,32:19000800,92:593775,4060:1},132),
    ("Suz",False,{0:218963130880,1:111675801600,2:70439280912,3:19926466560,
                  4:16546083840,6:10264854600,12:249080832,18:268107840,30:9729720,
                  42:2779920,54:135135,162:45760,1782:1},282)]:
    try:
        deadline=start+limit
        ctx=standard(ru,deadline)
        class_test(name,ctx,known,deadline)
        del ctx
    except (TimeoutError,AssertionError,ValueError,RuntimeError) as err:
        import traceback
        traceback.print_exc()
```


