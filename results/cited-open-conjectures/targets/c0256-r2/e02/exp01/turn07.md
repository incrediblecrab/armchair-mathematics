```python
from itertools import product
from functools import lru_cache
import time
import numpy as np

start = time.monotonic()
R = {
'H': '101011 1010101 11001101 101001011 101010011 101100011 1010010101 1010100101 1011000101 1100010101 1100110011 1101000011 10100001101 11001100101 11010000101'.split(),
'S': '110101 1010101 10110011 110001101 110010101 110100101 1010001101 1010010101 1010100011 1010100101 1100001011 1100110011 10100001011 10100110011 10110000101'.split()
}

@lru_cache(None)
def autom(r,k):
    # State stores enough suffix for all mask tests and at least k actual bits.
    pats = {'111'}
    for w in r:
        for x in product('01',repeat=w.count('0')):
            it=iter(x)
            v=''.join('1' if c=='1' else next(it) for c in w)
            if '111' not in v: pats.add(v)
    pref={''}|{p[:i] for p in pats for i in range(len(p))}
    for v in range(1<<k):
        if not v&(v>>1)&(v>>2):
            pref.add(format(v,'0%db'%k))
    states=['0'*k]; ids={states[0]:0}; trans=[]
    for p in states:
        row=[]
        for b in '01':
            t=p+b
            if any(t.endswith(w) for w in pats):
                row.append(-1);continue
            while t not in pref:t=t[1:]
            assert len(t)>=k
            if t not in ids:ids[t]=len(states);states.append(t)
            row.append(ids[t])
        trans.append(row)
    return np.array([int(p[-k:],2) for p in states],np.int32), np.array(trans,np.int32)

@lru_cache(None)
def joint(ra,rb,k):
    X,A=autom(ra,2);Y,B=autom(rb,k)
    n,m=len(X),len(Y)
    u=np.repeat(np.arange(n,dtype=np.int32),m)
    v=np.tile(np.arange(m,dtype=np.int32),n)
    E=[]
    for a,b in product(range(2),repeat=2):
        p=np.flatnonzero((A[u,a]>=0)&(B[v,b]>=0)).astype(np.int32)
        q=A[u[p],a]*m+B[v[p],b]
        E.append((p,q,2*X[u[p]]+a,2*Y[v[p]]+b,a,b))
    return n*m,E

def test(f,side,ra,rb):
    ds=[(d,j if side=='H' else -j-d) for d in (1,2)
        for j in range(len(f)-d) if f[j]==f[j+d]=='1']
    if not ds:return False
    # Pure period-3 in both free rows is a positive cycle, so no
    # modulus-independent potential is possible for this relaxation.
    if any(all(any((v-c)%3==0 for v,c in ((i,A),(i+d,A),(i+t,B),(i+t+d,B)))
               for i in range(3) for d,t in ds) for A,B in product(range(3),repeat=2)):
        return False
    top=max(t for d,t in ds)
    n,E=joint(ra,rb,max(2,max(top-t+d for d,t in ds)))
    P,Q,C=[],[],[]
    for p,q,x,y,a,b in E:
        ok=np.ones(len(p),bool)
        if a:
            for d,t in ds:
                r=top-t
                ok &= ((x&(1<<d))==0)|((y&(1<<r))==0)|((y&(1<<(r+d)))==0)
        P.append(p[ok]);Q.append(q[ok])
        C.append(np.full(ok.sum(),16*a+8*b-15 if side=='H' else 4*a+4*b-5,np.int32))
    P,Q,C=map(np.concatenate,(P,Q,C))
    z=np.zeros(n,np.int32)
    for it in range(50):
        zz=z.copy()
        np.maximum.at(zz,Q,z[P]+C)
        if np.array_equal(zz,z):
            assert (z[Q]>=z[P]+C).all()
            return True
        z=zz
    return False

def contains(x,f,n):
    p=int(f,2)
    return any(((x>>j)&p)==p for j in range(n-len(f)+1))

def compact(r):
    a=[]
    for w in sorted(set(r),key=lambda s:(len(s),s)):
        if not any(contains(int(w,2),f,len(w)) for f in a):a.append(w)
    return a

for roundno,L in enumerate((10,12,12,13,13)):
    old={s:tuple(compact(r)) for s,r in R.items()}
    for side in ('H','S'):
        ra=old['H']
        rb=old['S'] if side=='H' else tuple(w[::-1] for w in old['H'])
        for n in range(2,L+1):
            if time.monotonic()-start>235: break
            for x in range((1<<(n-1))+1,1<<n,2):
                if x&(x>>1)&(x>>2) or any(contains(x,w,n) for w in R[side]):continue
                f=format(x,'b')
                if test(f,side,ra,rb):R[side].append(f)
        R[side]=compact(R[side])
    print('round',roundno+1,'H:',R['H'],'S:',R['S'],flush=True)
    joint.cache_clear()
    if time.monotonic()-start>235:break

def count(m,r):
    # Count walks by number of zeros and total gap defect. The row
    # automaton already excludes 111; explicitly choose each zero gap.
    _,A=autom(tuple(r),2)
    import networkx as nx
    G=nx.DiGraph()
    tr={}
    for v in range(len(A)):
        q=A[v,0];row=[]
        for i in range(3):
            row.append(q)
            if q>=0:q=A[q,1]
        tr[v]=row[::-1]
        for q in row:
            if q>=0:G.add_edge(v,q)
    hs=list(range(5*m//8+1,2*m//3+1));D=2*m-3*hs[0]
    w=2*m+1;mask=(1<<(w*(D+1)))-1; unit=(1<<w)-1;ans=dict.fromkeys(hs,0)
    for c in nx.strongly_connected_components(G):
        if len(c)==1 and not any(G.has_edge(i,i) for i in c):continue
        vs=sorted(c);ids={v:i for i,v in enumerate(vs)}
        inc=[[] for _ in vs]
        for v in vs:
            for e,q in enumerate(tr[v]):
                if q in c:inc[ids[q]].append((ids[v],w*e))
        for j in range(len(vs)):
            a=[0]*len(vs);a[j]=1
            for z in range(1,m-hs[0]+1):
                a=[sum(a[p]<<b for p,b in I)&mask for I in inc]
                h=m-z
                if h in ans:ans[h]+=(a[j]>>(w*(2*m-3*h)))&unit
    assert all(n*m%(m-h)==0 for h,n in ans.items())
    return [ans[h]*m//(m-h) for h in hs]
for m in (128,256):
    print(m,'remaining labelled source counts:',count(m,R['H']),flush=True)
```
