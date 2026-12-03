```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes
import random
import shutil
import subprocess
import numpy as np
from sympy import Matrix, factorint

def scan_mcl():
    # Reconstruct the rational character packets, then test ALL their
    # multiplicity-free sums, without relying on a list of maximal subgroups.
    rng = random.Random(898128000)
    G = 898128000
    f = sum(1 << i for i in (0,1,5,6,7,9,11))
    code = [0]
    for i in range(12):
        c = f << i
        c |= (c.bit_count()%2) << 23
        code += [a^c for a in code]
    octads = [a for a in code if a.bit_count()==8]
    def bits(t): return [i for i in range(24) if int(t)>>i & 1]
    def mask(s): return sum(1<<int(i) for i in s)
    O = next(a for a in octads if a>>23)
    inside,outside = bits(O),bits(O^((1<<24)-1))
    meet = [a for a in octads if (a&O).bit_count()==4]
    def sig(r,s): return frozenset(a&O for a in meet if a>>r&1 and a>>s&1)
    def lift(cycle):
        p = list(range(24))
        for a,b in zip(cycle,cycle[1:]+cycle[:1]): p[a]=b
        by = {sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s]=by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        return np.array(p)
    seven = [i for i in inside if i!=23]
    coords = [np.array([(j+1)%23 for j in range(23)]+[23]),lift(seven[:3]),lift(seven)]
    w = np.ones(24,dtype=np.int16)
    w[23]=5
    X = np.zeros((276,24),dtype=np.int16)
    for i in range(23): X[i,i]=X[i,23]=4
    for j,o in enumerate(a for a in octads if a>>23): X[23+j,bits(o)]=2
    ix = {v.tobytes():i for i,x in enumerate(X) for v in (x,w-x)}
    def perm(Y): return np.array([ix[v.tobytes()] for v in Y],dtype=np.uint16)
    m23=[perm(X[:,np.argsort(p)]) for p in coords]
    def sext(Y,T):
        t=mask(T)
        blocks=[bits(t)]+[bits(a^t) for a in octads if a&t==t]
        Z=Y.copy()
        for i,b in enumerate(blocks):
            s=Y[:,b].sum(axis=1,keepdims=True)
            assert np.all(s%2==0)
            Z[:,b]=(1 if i==0 else -1)*(Y[:,b]-s//2)
        return Z
    r=seven[0]
    p=lift([r,23,seven[1]])
    for triple in combinations([i for i in range(23) if i!=r],3):
        Y=sext(sext(np.vstack([w,X]),[23,*triple]),[r,*triple])[:,np.argsort(p)]
        assert np.array_equal(Y[0],w)
        extra=perm(Y[1:])
        if max(extra[:23])>=23: break
    co3=m23+[extra]
    def orbit(gs,b,E):
        queue,tr=[b],{b:E}
        for y in queue:
            for g in gs:
                z=int(g[y])
                if z not in tr:
                    tr[z]=g[tr[y]]
                    queue.append(z)
        return queue,tr
    def stab(gs,pts,tr,E,num):
        inv={y:np.argsort(t).astype(np.uint16) for y,t in tr.items()}
        out=[]
        for _ in range(15*num):
            y,g=rng.choice(pts),rng.choice(gs)
            s=inv[int(g[y])][g[tr[y]]]
            if np.any(s!=E): out.append(s)
            if len(out)==num: break
        return out
    E=np.arange(276,dtype=np.uint16)
    m22=stab(m23,*orbit(m23,0,E),E,9)
    st=stab(co3,*orbit(co3,0,E),E,30)
    for a in st:
        b=a[m22[0][np.argsort(a)]]
        if max(b[1:23])>=23: break
    else: raise ArithmeticError("missing McL generator")
    gs=[(g[1:]-1).astype(np.uint16) for g in m22+[b]]
    E=np.arange(275,dtype=np.uint16)
    V=2*X-w
    V=(V*np.sign(V@V[0])[:,None])[1:]
    adj=np.ascontiguousarray((V@V.T)<0,dtype=np.uint8)
    assert np.unique(adj.sum(axis=1)).tolist() in [[112],[162]]
    assert all(np.array_equal(adj[g[:,None],g],adj) for g in gs)
    def chain():
        for _ in range(8):
            size,gen,ts=G,gs,[]
            while size>1 and gen:
                b=int(np.flatnonzero(gen[0]!=E)[0])
                pts,tr=orbit(gen,b,E)
                assert size%len(pts)==0
                size//=len(pts)
                ts.append(np.array(list(tr.values())))
                if size>1: gen=stab(gen,pts,tr,E,32)
            if size==1: return ts
        raise ArithmeticError("failed to certify McL")
    ts=chain()
    lengths=list(map(len,ts))
    cut=min(range(len(ts)+1),key=lambda j:max(prod(lengths[:j]),prod(lengths[j:])))
    def compose(ts):
        a=E[None,:]
        for t in ts: a=a[:,t].reshape(-1,len(E))
        return np.ascontiguousarray(a)
    A,B=compose(ts[:cut]),compose(ts[cut:])
    Ai,Bi=(np.argsort(t,axis=1).astype(np.uint16) for t in (A,B))
    if len(B)>len(A): A,Ai,B,Bi=Bi,B,Ai,A
    assert len(A)*len(B)==G
    print("McL stabilizer chain",lengths,flush=True)
    def powers(a):
        pw=[E,a]
        while not np.array_equal(pw[-1],E):
            pw.append(a[pw[-1]])
            assert len(pw)<=65
        return pw
    src=r'''
#include <stdint.h>
#include <stddef.h>
void signatures(const uint16_t *X,int m,const uint16_t *g,const uint8_t *adj,uint64_t *ans){
    for(int row=0;row<m;row++){
        const uint16_t *x=X+275*(size_t)row;
        uint16_t p[275],cy[275];uint8_t seen[275]={0};uint64_t h=0;
        for(int i=0;i<275;i++)p[i]=x[g[i]];
        for(int i=0;i<275;i++)if(!seen[i]){
            int k=0,j=i;
            do{cy[k++]=j;seen[j]=1;j=p[j];}while(j!=i);
            for(int u=0;u<k;u++){
                int c=0;for(int v=0;v<k;v++)c+=adj[275*cy[u]+cy[v]];
                uint64_t z=(uint64_t)(k*276+c)+0x9e3779b97f4a7c15ULL;
                z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
                z=(z^(z>>27))*0x94d049bb133111ebULL;
                h+=z^(z>>31);
            }
        }
        ans[row]=h;
    }
}'''
    with TemporaryDirectory() as tmp:
        so=str(Path(tmp)/"mcl.so")
        subprocess.run([shutil.which("cc"),"-x","c","-O3","-shared","-fPIC","-o",so,"-"],
                       input=src,text=True,check=True)
        fn=ctypes.CDLL(so).signatures
        fn.argtypes=[ctypes.c_void_p,ctypes.c_int]+[ctypes.c_void_p]*3
        fn.restype=None
        def signatures(X,g=E):
            X=np.ascontiguousarray(X,dtype=np.uint16).reshape(-1,275)
            out=np.empty(len(X),dtype=np.uint64)
            fn(X.ctypes.data,len(X),g.ctypes.data,adj.ctypes.data,out.ctypes.data)
            return out
        def key(p): return int(signatures(p)[0])
        invgs=[np.argsort(g).astype(np.uint16) for g in gs]
        inventory={key(E):(1,1,G,E)}
        p=E
        total=1
        for it in range(2500):
            for _ in range(rng.randrange(3,14)): p=rng.choice(gs)[p]
            pw=powers(p)
            o=len(pw)-1
            for j in range(1,o):
                if o%j: continue
                a=pw[j]
                k=key(a)
                if k in inventory: continue
                d=o//j
                units=[v for v in range(1,d) if gcd(v,d)==1]
                left=Counter(row.tobytes() for row in np.take_along_axis(B,a[Bi],axis=1))
                def cnt(q):
                    return sum(left.get(row.tobytes(),0) for row in np.take_along_axis(Ai,q[A],axis=1))
                cent=cnt(a)
                norm=cent+sum(cnt(pw[j*v]) for v in units[1:])
                assert cent and norm%cent==0 and G%norm==0
                c=G//norm*len(units)
                inventory[k]=(d,c,cent,a.copy())
                total+=c
                assert total<=G
            if total==G: break
        print("rational inventory coverage",total,"/",G,"distinct signatures",len(inventory),flush=True)
        if total!=G: return
        del A,Ai,B,Bi,left
        entries=sorted(inventory.items(),key=lambda z:(z[1][0],z[1][1],z[0]))
        keys=[k for k,_ in entries]
        names={k:i for i,k in enumerate(keys)}
        orders=[v[0] for _,v in entries]
        sizes=[v[1] for _,v in entries]
        ordinary=[G//v[2] for _,v in entries]
        reps=[v[3] for _,v in entries]
        ncl=sum(c//s for c,s in zip(sizes,ordinary))
        print("rational classes (order, size, number of ordinary classes)",
              [(o,c,c//s) for o,c,s in zip(orders,sizes,ordinary)],flush=True)
        def all_conjugates(j):
            a=reps[j]
            pw=powers(a)
            d=orders[j]
            queue=list(dict.fromkeys(pw[v].tobytes() for v in range(1,d) if gcd(v,d)==1))
            seen=set(queue)
            for x in queue:
                b=np.frombuffer(x,dtype=np.uint16)
                for g,gi in zip(gs,invgs):
                    z=g[b[gi]].tobytes()
                    if z not in seen:
                        seen.add(z)
                        queue.append(z)
            assert len(queue)==sizes[j]
            return np.frombuffer(b''.join(queue),dtype=np.uint16).reshape(-1,275)
        r=len(reps)
        joint=Matrix.zeros(r)
        for jj,j in enumerate(sorted(range(1,r),key=sizes.__getitem__)):
            if sizes[j]>300000:
                print("remaining rational class too large for this pass",flush=True)
                return
            C=all_conjugates(j)
            M=[]
            for a in reps:
                keys0,counts=np.unique(signatures(C,a),return_counts=True)
                row=[0]*r
                for h,c in zip(keys0,counts): row[names[int(h)]]=int(c)
                M.append(row)
            assert all(sum(row)==sizes[j] for row in M)
            assert all(sizes[i]*M[i][k]==sizes[k]*M[k][i] for i in range(r) for k in range(r))
            joint+=((2*jj+1)**2)*Matrix(M)
            ev=joint.eigenvects()
            print("class sum",orders[j],sizes[j],"joint distinct eigenvalues",len(ev),"of",r,flush=True)
            if len(ev)==r: break
        else: raise ArithmeticError("rational algebra not separated")
        packets=[]
        tot=0
        for _,mult,vecs in ev:
            assert mult==1
            v=vecs[0]/vecs[0][0]
            m=Fraction(G,sum(int(s)*Fraction(x)**2 for s,x in zip(sizes,v)))
            assert m.denominator==1
            m=m.numerator
            t=prod(int(p) for p,e0 in factorint(m).items() if e0%2)
            d=isqrt(m//t)
            assert t*d*d==m
            row=[Fraction(x)*t*d for x in v]
            assert all(x.denominator==1 for x in row)
            packets.append((d,t,list(map(int,row))))
            tot+=t
        print("ordinary class count and sum of minimal Galois packet sizes",ncl,tot,flush=True)
        assert tot==ncl
        packets.sort()
        assert packets[0][:2]==(1,1) and packets[0][2]==[1]*r
        print("ordinary degrees and Galois packet sizes",[(d,t) for d,t,_ in packets],flush=True)
        T=np.array([row for _,_,row in packets],dtype=np.int64)
        assert np.array_equal((T*np.array(sizes))@T.T,np.diag([G*t for _,t,_ in packets]))
        def mobius(k):
            fac=factorint(k)
            return 0 if any(e>1 for e in fac.values()) else (-1)**len(fac)
        powerpar=[]
        unitsizes=[]
        for i,a in enumerate(reps):
            o=orders[i]
            unitsizes.append(sum(gcd(j,o)==1 for j in range(1,o+1)))
            pw=powers(a)
            divs=[j for j in range(1,o+1) if o%j==0]
            for j in divs:
                powerpar.append((j,[(mobius(j//v),names[key(pw[v])]) for v in divs if j%v==0]))
        candidates=[]
        for lo in range(1,1<<(r-1),4096):
            z=np.arange(lo,min(lo+4096,1<<(r-1)),dtype=np.int64)
            flags=(z[:,None]>>np.arange(r-1))&1
            V=1+flags@T[1:]
            good=(G%V[:,0]==0)&np.all(V>=0,axis=1)
            for vals,flags0 in zip(V[good].tolist(),flags[good].tolist()):
                n=vals[0]
                if any(c*y%n for c,y in zip(ordinary,vals)): continue
                if any(c*y%(n*phi) for c,y,phi in zip(sizes,vals,unitsizes)): continue
                if any(y and (G//n)%o for y,o in zip(vals,orders)): continue
                ok=True
                for j,terms in powerpar:
                    a=sum(m*vals[k] for m,k in terms)
                    if a<0 or a%j:
                        ok=False
                        break
                if not ok: continue
                D=sum(s for s,y in zip(sizes,vals) if not y)
                rank=1+sum(t*f for (_,t,_),f in zip(packets[1:],flags0))
                candidates.append((Fraction(D,G),n,rank,D,
                                   [d for (d,t,_),f in zip(packets[1:],flags0) if f]))
        assert candidates
        print("ALL McL rational multiplicity-free candidates after necessary coset tests:",
              len(candidates),"degrees",sorted(set(z[1] for z in candidates)),flush=True)
        print("smallest candidates (delta, index, rank, D, nontrivial packet degrees)",
              sorted(candidates)[:12],flush=True)
        print("candidates strictly below 89/325",sum(d<Fraction(89,325) for d,*_ in candidates),flush=True)
scan_mcl()
```
