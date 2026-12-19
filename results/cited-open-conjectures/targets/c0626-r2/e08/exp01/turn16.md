```python
from itertools import product, combinations, combinations_with_replacement, islice
from collections import Counter
import ctypes, os, shutil, subprocess, tempfile, time
import numpy as np

# Classify the quadratic deficiency of EVERY N5-free rank-seven full support,
# including the 10,520 previously untested orbits with at most two private sites.
# Use byte-row elimination over F5; only the linear algebra inner loop is compiled.
tmp=tempfile.TemporaryDirectory()
src=os.path.join(tmp.name,"rank.c")
lib=os.path.join(tmp.name,"rank.so")
with open(src,"w") as f:
    f.write(r"""
#include <stdint.h>
#include <string.h>
int rank5(const uint8_t *a,int n,int d){
    uint8_t basis[196][5][196], used[196]={0}, row[196];
    const uint8_t inv[5]={0,1,3,2,4};
    int rank=0;
    for(int i=0;i<n;i++){
        memcpy(row,a+(size_t)i*d,d);
        for(int j=0;j<d;j++){
            unsigned s=row[j];
            if(!s)continue;
            if(used[j]){
                const uint8_t *b=basis[j][s];
                for(int k=j;k<d;k++){
                    unsigned char v=row[k]+b[k];
                    row[k]=(v>=5)?v-5:v;
                }
            }else{
                used[j]=1;
                for(int t=1;t<=4;t++){
                    unsigned z=(5-t)*inv[s]%5;
                    for(int k=j;k<d;k++)basis[j][t][k]=row[k]*z%5;
                }
                if(++rank==d)return rank;
                break;
            }
        }
    }
    return rank;
}
""")
subprocess.run([shutil.which("cc") or "gcc","-O3","-shared","-fPIC",src,"-o",lib],check=True)
fn=ctypes.CDLL(lib).rank5
fn.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_int]
fn.restype=ctypes.c_int
def rank(A):
    a=np.ascontiguousarray(A%5,dtype=np.uint8)
    return fn(a.ctypes.data,*a.shape)
rng=np.random.default_rng(591317)
for n in (1,5,50,196):
    assert rank(np.eye(n,dtype=np.uint8))==n
    a=rng.integers(0,5,(n+3,n),dtype=np.int16)
    a[:,-1]=a[:,0]*3
    if n>1:assert rank(a)<n

def match(t):
    if not t:yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
M=M[rng.permutation(len(M))]
ll=np.empty((945,10),dtype=int)
for t in range(5):
    for i in range(2):ll[np.arange(945),M[:,t,i]]=t
B=np.eye(5,dtype=np.int16)[ll,:4]-np.eye(5,dtype=np.int16)[ll[:,0,None],:4]
p4=list(combinations(range(4),2)); p7=list(combinations(range(7),2))
ex=np.stack([B[:,i+1,a]*B[:,j+1,b]-B[:,i+1,b]*B[:,j+1,a]
             for i,j in p7 for a,b in p4],axis=1).reshape(945,21,6)
drop={(p7.index((a,d)),p7.index((b,c))) for a,b,c,d in combinations(range(7),4)}
qi,qj=np.array([v for v in combinations_with_replacement(range(21),2) if v not in drop]).T
T=np.array(list(product(range(5),repeat=2)),dtype=np.int16)
gl=np.array([((T@np.array([[a,b],[c,d]])%5)@np.array([5,1]))
             for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5])
pw=32**np.arange(10,dtype=np.int64)
todo=set()
it=combinations_with_replacement(range(25),7)
while batch:=list(islice(it,32768)):
    p=np.array(batch,dtype=np.int16)
    last=((-T[p].sum(axis=1)-[1,1])%5)@np.array([5,1])
    ok=last>=p[:,-1]; n=int(ok.sum())
    z=np.column_stack((p[ok],last[ok],np.full(n,1),np.full(n,5)))
    todo.update((np.sort(z,axis=1)@pw).tolist())
hist=Counter(); bad=[]; start=time.monotonic()
while todo:
    key=todo.pop(); g=key//pw%32
    z=np.sort(gl[:,g],axis=1)
    ok=(z==1).any(axis=1)&(z==5).any(axis=1)
    todo.difference_update((z[ok]@pw).tolist())
    tips=int((g==0).sum())
    if ((T[1:]@T[g].T%5).sum(axis=1)==5).any():continue
    G=T[g]
    i,j=next((i,j) for i,j in combinations(range(1,10),2)
             if (int(G[i,0])*int(G[j,1])-int(G[i,1])*int(G[j,0]))%5)
    free=[t for t in range(1,10) if t not in (i,j)]
    G=G[[0]+free+[i,j]]
    A=(G[M[:,:4]].sum(axis=2)%5).transpose(0,2,1)
    q=[]
    for a,b in p4:
        c,d=sorted(set(range(4))-{a,b})
        q.append((-1)**(a+b-1)*(A[:,0,c]*A[:,1,d]-A[:,0,d]*A[:,1,c]))
    P=(ex*(np.stack(q,axis=1)%5)[:,None,:]).sum(axis=2)%5
    R=P[:245]
    deficiency=196-rank(R[:,qi]*R[:,qj])
    if deficiency:deficiency=196-rank(P[:,qi]*P[:,qj])
    hist[tips,deficiency]+=1
    if deficiency>=4 and tips<=3:bad.append((tuple(g.tolist()),deficiency))
print("N5-free full rank seven: (private vertices, exact extra quadrics) -> affine orbits",
      sorted(hist.items()),flush=True)
print("All >=4-deficiency parents with <=3 private sites:",bad,flush=True)
assert sum(hist.values())==10656
# Rank-six application: a rank-three Gale matrix has at most three zero
# columns, since four private vertices leave six full sites of rank <=2
# (24 terms > s5(C5^2)=17). Project its columns along any projective point
# avoiding the <=10 nonzero column directions: 31 possibilities before
# exclusions. This lifts the full sites to an N5-free rank-seven parent
# without adding private vertices. Quadrics on rank-six scalar matching
# normals inject into the parent's extra quadrics by contraction with the
# projection kernel. For a residual simplex and a proper hyperplane cut,
# the six isolated-vertex directions in the 4D slice dual impose at most
# six conditions on ten quadrics. Thus deficiency <4 in one parent suffices
# for profiles (3^6) and (2,3^4,4), including cuts isolating one vertex.
print("Elapsed classification seconds",round(time.monotonic()-start,1))
tmp.cleanup()
```
