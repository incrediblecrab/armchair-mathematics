```python
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as ct
import subprocess
import numpy as np
from sympy import factorint

# Co1: cover whole Sylow 3-, 5-, and 7-subgroups, not just the elements
# that fix a minimal-vector line. Use three rootless Leech neighbor models.
ORDER = 4157776806543360000
print("Co1 order factors", factorint(ORDER), flush=True)

def signed_perms_ternary(C):
    # Enumerate projective linear maps on the twelve columns of [I|C],
    # retaining both linear lifts and their induced signed permutations.
    src = r'''
#include <cstdint>
#include <cstring>
using U=uint8_t;
static int add[729][729],neg[729],lab[729],col[24],acc[6],q[12],num,cap;
static const int8_t* C;
static U* out;
static int sumcol(int j,int n){
    int u=0;
    for(int i=0;i<n;++i){
        int c=C[i*6+j];
        if(c)u=add[u][c==1?acc[i]:neg[acc[i]]];
    }
    return u;
}
static void search(int i,int mask){
    if(i==5 && lab[sumcol(5,5)]<0)return;
    if(i==6){
        for(int j=0;j<6;++j){
            int k=lab[sumcol(j,6)];
            if(k<0 || (mask>>(k%12)&1))return;
            q[6+j]=k; mask|=1<<(k%12);
        }
        if(num<cap)for(int j=0;j<12;++j)out[num*12+j]=q[j];
        ++num;return;
    }
    for(int k=0;k<24;++k)if(!(mask>>(k%12)&1)){
        q[i]=k;acc[i]=col[k];search(i+1,mask|(1<<(k%12)));
    }
}
extern "C" int enumerate(const int8_t *matrix,U *output,int capacity){
    C=matrix;out=output;cap=capacity;num=0;
    std::memset(lab,-1,sizeof(lab));
    for(int a=0;a<729;++a)for(int b=0;b<729;++b){
        int s=0;
        for(int f=1;f<729;f*=3)s+=((a/f%3+b/f%3)%3)*f;
        add[a][b]=s;if(!s)neg[a]=b;
    }
    for(int j=0;j<12;++j){
        int z=0;
        for(int i=5;i>=0;--i)z=3*z+(j<6?(i==j):(C[i*6+j-6]+3)%3);
        col[j]=z;col[j+12]=neg[z];lab[z]=j;lab[neg[z]]=j+12;
    }
    search(0,0);return num;
}
'''
    with TemporaryDirectory() as d:
        path = Path(d)/"golay.cpp"
        libpath = Path(d)/"golay.so"
        path.write_text(src)
        subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(path),"-o",str(libpath)],check=True)
        fn = ct.CDLL(str(libpath)).enumerate
        fn.argtypes = [ct.c_void_p,ct.c_void_p,ct.c_int]
        fn.restype = ct.c_int
        P = np.empty((190080,12),dtype=np.uint8)
        m = fn(C.ctypes.data,P.ctypes.data,len(P))
        assert m == len(P)
    return P

def screen(p,G,P):
    G = np.asarray(G,dtype=np.int16)%p
    k,n = G.shape
    assert n*(p-1)==24 and n==2*k and np.all(G@G.T%p==0)
    K = np.array(list(product(range(p),repeat=k)),dtype=np.int16)@G%p
    Kset = {a.tobytes() for a in K}
    assert len(Kset)==p**k
    wt = min(np.count_nonzero(a) for a in K if np.any(a))
    assert wt*(p-1)>2*p

    # N is the overlattice of A_{p-1}^n with glue K: block i has
    # sum zero and all coordinates congruent to a_i/p modulo Z.
    # It is even unimodular, and the weight bound leaves precisely the
    # original roots. rho has block (-(p-1)/2,...,(p-1)/2).
    # If rho.z=1 for a simple root z, the neighbor is
    # ker(rho . - mod p in N) + Z*(rho/p-z).
    # Nontrivial neighbor cosets have norm >= n*sum(j^2)/p^2 > 2:
    # in every block the fractional coordinates run over F_p/p.
    rho = np.arange(-(p//2),p//2+1,dtype=np.int32)
    normrho = int(n*(rho@rho))
    assert normrho==2*p*(p+1) and normrho>2*p*p
    print("A"+str(p-1)+"^"+str(n), "glue words",len(K),"min weight",wt,
          "rho^2",normrho,"nonintegral-coset lower bound",f"{normrho}/{p*p}",flush=True)

    # The *other* even unimodular neighbor of that kernel is unique.
    # Thus preserving N and the line of rho in N/pN preserves the Leech
    # lattice just constructed. Independent block shifts j->j+a_i, a in
    # K, preserve that line, since (shift(rho)-rho)/p has glue +/-a.
    # A signed block permutation (sigma,e) acts by e_i times the
    # relabeling j->e_i*j, fixing rho. Global relabeling j->d*j takes
    # rho to a scalar multiple modulo pN, and scales shifts by d.
    P = np.ascontiguousarray(P,dtype=np.uint8)
    assert P.shape[1]==n and len({r.tobytes() for r in P})==len(P)
    perms = np.concatenate((P,(P+n)%(2*n)),axis=1)
    ident = np.arange(2*n,dtype=np.uint8)
    permkeys = {r.tobytes() for r in perms}
    assert ident.tobytes() in permkeys
    def action(g,words):
        dest = g[:n]%n
        signs = np.where(g[:n]<n,1,-1)
        out = np.empty_like(words)
        out[...,dest] = (words*signs)%p
        return out
    # The explicit code-column test in the ternary enumeration already
    # checks every signed map. Also verify the displayed generating code
    # directly for a deterministic sample (all maps for p=5,7).
    for g in perms[::max(1,len(perms)//127)]:
        assert all(w.tobytes() in Kset for w in action(g,G))
    size = int(len(K)*len(P))
    assert ORDER%(p**factorint(size)[p])==0 and factorint(size)[p]==factorint(ORDER)[p]
    print("Certified full Sylow valuation",p,factorint(size)[p],
          "shift group",len(K),"signed block group",len(P),flush=True)

    # Enumerate all projected order-p classes, not one representative
    # guessed from its cycle structure. Conjugators below are also signed.
    jj = np.arange(len(perms))[:,None]
    pp = perms.copy()
    for _ in range(p-1): pp=perms[jj,pp]
    mask=np.all(pp==ident,axis=1)&np.any(perms!=ident,axis=1)
    unseen={a.tobytes() for a in perms[mask]}
    inverses=np.argsort(perms,axis=1).astype(np.uint8)
    types=[(ident,1)]
    while unseen:
        t=np.frombuffer(min(unseen),np.uint8)
        conj=perms[jj,t[inverses]]
        orb={a.tobytes() for a in conj}
        assert orb<=unseen
        types.append((t,len(orb))); unseen-=orb

    resolved=True
    for t,psz in types:
        Kt=action(t,K)
        differences=(K-Kt)%p
        # Work modulo (1-t)K, exactly the additional fusion supplied by
        # conjugating by shifts. Store all cosets as integer arrays.
        delta=np.unique(differences,axis=0)
        cosets={}; repwords=[]
        for a in K:
            if a.tobytes() in cosets: continue
            idx=len(repwords); repwords.append(a)
            for x in (delta+a)%p: cosets[x.tobytes()]=idx
        assert len(cosets)==len(K)
        counts=Counter(); misses=[]
        for idx,a in enumerate(repwords):
            if np.array_equal(t,ident) and not np.any(a): continue
            power=np.zeros(n,dtype=np.int16)
            tp=ident.copy()
            options=[]
            for r in range(1,p+1):
                power=(a+action(t,power))%p
                tp=t[tp]
                if 1<r<p: options.append((r,power.copy(),tp.copy()))
            if np.any(power): continue
            assert np.array_equal(tp,ident)
            witness=None
            if np.array_equal(t,ident):
                # Apply the global block relabeling with d=1/2.
                witness=(2,pow(2,-1,p))
            else:
                for r,b,tr in options:
                    normal=perms[np.all(perms[:,tr]==t[perms],axis=1)]
                    for g in normal:
                        x=action(g,b)
                        for d in range(1,p):
                            if cosets[((d*x)%p).tobytes()]==idx:
                                witness=(r,d);break
                        if witness:break
                    if witness:break
            if witness: counts[witness]+=1
            else:
                resolved=False
                misses.append(a.tolist())
        print("p",p,"projected class size",psz,"t =",t[:n].tolist(),
              "shift coboundaries",len(delta),"order-p coset certificates (r,d):counts",
              dict(counts),"unresolved shift cosets",misses,flush=True)
    return resolved

C=np.zeros((6,6),dtype=np.int8)
C[:5,5]=C[5,:5]=1
for i in range(5):
    for j in range(5):
        if i!=j: C[i,j]=1 if (i-j)%5 in (1,4) else -1
assert np.array_equal(C@C.T,5*np.eye(6,dtype=np.int8))
G3=np.hstack((np.eye(6,dtype=np.int8),C))
P3=signed_perms_ternary(C)
r3=screen(3,G3,P3)

# Extended quadratic Reed-Solomon code; x -> a*x+b and the matching
# sign on the infinity coordinate preserve the quadratic evaluation code.
G5=[[1,1,1,1,1,0],[0,1,2,3,4,0],[0,1,4,4,1,1]]
P5=np.array([[(a*i+b)%5 for i in range(5)]+[5 if a*a%5==1 else 11]
             for a in range(1,5) for b in range(5)],dtype=np.uint8)
r5=screen(5,G5,P5)
r7=screen(7,[[1,0,2,3],[0,1,-3,2]],np.array([[0,1,2,3]],dtype=np.uint8))

for p in (11,13,23):
    assert factorint(ORDER)[p]==1
    print("Co1",p,"cyclic Sylow of prime order; nontrivial normalizer action by Burnside.")
print("Co1 odd-prime screens complete:",r3 and r5 and r7,
      "; combine only certified prime cases with the preceding 2- and 4-class screens.")
```
