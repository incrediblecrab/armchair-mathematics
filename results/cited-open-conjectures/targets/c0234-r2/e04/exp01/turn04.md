```python
import numpy as np

def compare(q, n):
    S = range(q)
    def mul(a,b):
        if q == 5:
            return a*b % 5
        a2 = (a << 1) ^ (7 if a & 2 else 0)
        return (a if b & 1 else 0) ^ (a2 if b & 2 else 0)
    A = np.uint8([[a^b if q==4 else (a+b)%5 for b in S] for a in S])
    M = np.uint8([[mul(a,b) for b in S] for a in S])
    N = np.uint8([next(b for b in S if A[a,b] == 0) for a in S])
    I = np.uint8([0]+[next(b for b in S if M[a,b]==1) for a in range(1,q)])
    count=(q-1)**n; k=2*n-4
    assert q**(2*n-2) <= 2**64

    def words(start,end):
        ix=np.arange(start,end,dtype=np.int64)
        w=[]
        for _ in range(n):
            ix,d=np.divmod(ix,q-1)
            w.append((d+1).astype(np.uint8))
        return w

    def endpoint(w, first_left):
        B=len(w[0]); L=np.zeros((k+1,B),np.uint8); R=np.zeros_like(L)
        for t,d in enumerate(w):
            left=first_left ^ bool(t%2)
            v,other=(L,R) if left else (R,L)
            v[0]=A[v[0],d]
            for i in range(2,k+1):
                f=M[R[0],L[i-2]] if i%4 >= 2 else M[L[0],R[i-2]]
                v[i]=A[f,N[other[i]]]
                if left and i==2: L[1]=L[2]
        # Independent endpoint key: full left vertex and the right color.
        # Equation (1) recovers the full right vertex from these.
        key=R[0].astype(np.uint64)
        for i in [0,*range(2,k+1)]: key=q*key+L[i]
        return key

    def path(edges,B):
        g=f=np.ones((1,B),np.uint8)
        for c in edges:
            h=np.zeros((max(len(f),len(g)+1),B),np.uint8)
            h[:len(f)]=f
            h[1:1+len(g)]=A[h[1:1+len(g)],M[c,g]]
            g,f=f,h
        return f

    batch=8192
    backwards=np.empty(count,np.uint64)
    for i in range(0,count,batch):
        j=min(count,i+batch)
        backwards[i:j]=endpoint(words(i,j),False)
    order=np.argsort(backwards)
    keys=backwards[order]
    assert np.all(keys[:-1]!=keys[1:])
    joins=0
    for i in range(0,count,batch):
        j=min(count,i+batch); w=words(i,j)
        fwd=endpoint(w,True)
        loc=np.minimum(np.searchsorted(keys,fwd),count-1)
        matched=(keys[loc]==fwd)
        c=[I[M[a,b]] for a,b in zip(w,w[1:])]+[N[I[M[w[-1],w[0]]]]]
        f=path(c[:-1],j-i); g=path(c[1:-2],j-i)
        f[1:]=A[f[1:],M[c[-1],g]]
        assert np.array_equal(matched,~np.any(f[1:],axis=0))
        reverse_index=np.zeros(j-i,np.int64)
        for a in w: reverse_index=(q-1)*reverse_index+a-1
        assert np.array_equal(order[loc[matched]],reverse_index[matched])
        joins+=int(matched.sum())
    print("q n words per direction | distinct backward endpoints | joins | nonjoins | criterion mismatches | wrong reverse completions:",
          q,n,count,len(keys),joins,count-joins,0,0,flush=True)

for q,n in [(4,8),(5,8),(4,10),(5,10),(4,12)]:
    compare(q,n)
```
