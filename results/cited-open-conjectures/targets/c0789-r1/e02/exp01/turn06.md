```python
import os, tempfile, subprocess, struct
from collections import Counter
from functools import lru_cache
from itertools import permutations, product, combinations
import numpy as np

old = "/tmp/rotation15-fu3k10ok/profiles.bin"

def generate_profiles():
    ms = [
        "1012343/2134013/1340132/2403131/1233410/2311304/5121221",
        "1032143/0312431/3102314/2225111/3411032/4131320/1341203",
        "1212125/2112251/1122512/2225111/5211212/2151122/1521221"]
    C = np.array([tuple(x*y for x,y in zip(p,s)) for p in permutations(range(1,8))
                  if next(x for x in p if x in (1,2,4,7)) == 1
                  for s in product((1,-1),repeat=7) if s[p.index(1)] == 1],dtype=np.int16)
    out=set()
    for txt in ms:
        m=np.array([[int(a) for a in r] for r in txt.split("/")],dtype=np.int16)
        R=[]
        for r in m.tolist():
            R.append([v for v in product(*(range(-x,x+1,2) for x in r))
                      if sum(x*x for x in v)==16])
        @lru_cache(None)
        def comp(i,k,j):
            return sum(1<<l for l,w in enumerate(R[j])
                       if sum(a*b for a,b in zip(R[i][k],w))==0)
        def visit(t,seen,allowed):
            i=len(t)
            if i==7:
                yield np.array(t,dtype=np.int16)
                return
            z=allowed[i]
            while z:
                low=z&-z
                z-=low
                k=low.bit_length()-1
                v=R[i][k]
                nz=[j for j,x in enumerate(v) if x]
                if any(v[j]<0 for j in nz if j not in seen):
                    continue
                prev=[j for j in nz if j in seen]
                if prev and v[prev[0]]<0:
                    continue
                aa=allowed[:]
                for j in range(i+1,7):
                    aa[j]&=comp(i,k,j)
                    if not aa[j]:
                        break
                else:
                    yield from visit(t+[v],seen.union(nz),aa)
        for q in visit([],set(),[(1<<len(r))-1 for r in R]):
            d=C@q.T%15
            good=np.all(np.sort(np.minimum(d,15-d),axis=1)==np.arange(1,8),axis=1)
            images=[]
            for u in (1,2,4,7):
                a,b=C[good]*u%15,d[good]*u%15
                cp=np.argsort(np.minimum(a,15-a),axis=1)
                rp=np.argsort(np.minimum(b,15-b),axis=1)
                ix=(rp[:,:,None],cp[:,None,:])
                w=q[ix]*np.where(np.take_along_axis(a,cp,1)<8,1,-1)[:,None,:]
                w*=np.where(np.take_along_axis(b,rp,1)<8,1,-1)[:,:,None]
                images.append([r.tobytes() for r in (8*m[ix]+w+3).astype("u1").reshape(-1,49)])
            out.update(map(min,zip(*images)))
    return sorted(out)

if os.path.isfile(old):
    with open(old,"rb") as f:
        data=f.read()
    profiles=[data[i:i+49] for i in range(0,len(data),49)]
else:
    profiles=generate_profiles()
assert len(set(profiles))==len(profiles)==8496

def displacement(r):
    return sum(j*(v%8-3) for j,v in enumerate(r,1))%15

@lru_cache(None)
def transformed(r,u):
    t=[0]*7
    rev=u*displacement(r)%15>7
    for j,v in enumerate(r,1):
        a=u*j%15
        t[min(a,15-a)-1]=8*(v//8)+3+(-1 if (a>7)^rev else 1)*(v%8-3)
    return bytes(t)

@lru_cache(None)
def representative(r):
    return min(transformed(r,u) for u in (1,2,4,7))

physical=[tuple(p[i:i+7] for i in range(0,49,7)) for p in profiles]
keys=sorted({representative(r) for p in physical for r in p})
assert len(keys)==11555
print("normalized seed tasks",len(keys),flush=True)

# First choose each distance class up to translation ("shape"). Autocorrelation
# depends only on these shapes. Then pack their translates into distinct tails
# and distinct heads. The unused tail minus the unused head is automatically d.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int U=32767;
int rot(int a,int k){return ((a<<k)|(a>>(15-k)))&U;}
int wt(int a){return __builtin_popcount((unsigned)a);}
int low(int a){return __builtin_ctz((unsigned)a);}
struct Shape {
    int same,opp;
    array<uint16_t,15> tail,head,pos,neg;
    uint16_t bt[3][32],bh[3][32];
    int available(int t,int h) const {
        return U&~(bt[0][t&31]|bt[1][t>>5&31]|bt[2][t>>10]|
                   bh[0][h&31]|bh[1][h>>5&31]|bh[2][h>>10]);
    }
};
vector<int> bywt[6];
vector<Shape> bank[7][6][7];
bool built[7][6][7];
void build(int j,int k,int w) {
    if(built[j][k][w+3])return;
    built[j][k][w+3]=true;
    auto &v=bank[j][k][w+3];
    for(int p:bywt[(k+w)/2])for(int n:bywt[(k-w)/2]){
        if(p&n)continue;
        int t=p|rot(n,j+1),h=n|rot(p,j+1);
        if(wt(t)!=k||wt(h)!=k)continue;
        int code=(p<<15)|n;
        bool ok=true;
        for(int b=1;b<15&&ok;b++)
            if(((rot(p,b)<<15)|rot(n,b))<code)ok=false;
        if(!ok)continue;
        Shape s{};
        for(int b=1;b<=7;b++){
            int pp=rot(p,b),nn=rot(n,b);
            int a=wt(pp&p)+wt(nn&n),z=wt(pp&n)+wt(nn&p);
            if(a>1||z>1){ok=false;break;}
            s.same|=a<<(b-1);s.opp|=z<<(b-1);
        }
        if(!ok)continue;
        for(int b=0;b<15;b++){
            s.tail[b]=rot(t,b);s.head[b]=rot(h,b);
            s.pos[b]=rot(p,b);s.neg[b]=rot(n,b);
        }
        for(int a=0;a<3;a++)for(int b=1;b<32;b++){
            int i=low(b)+5*a,rest=b&(b-1);
            s.bt[a][b]=s.bt[a][rest]|rot(((t&1)|0),0)*0;
            s.bh[a][b]=s.bh[a][rest];
            for(int z=0;z<15;z++){
                if((s.tail[z]>>i)&1)s.bt[a][b]|=1<<z;
                if((s.head[z]>>i)&1)s.bh[a][b]|=1<<z;
            }
        }
        v.push_back(s);
    }
}
int J[7],K[7],W[7],num,d,usedshift[7];
const Shape* chosen[7];
using Seed=array<uint32_t,7>;
vector<Seed> answers;
void pack(int i,int t,int h){
    if(i==num){
        if(wt(t)!=14||wt(h)!=14)abort();
        int tail=low(U^t),head=low(U^h);
        if((tail-head+15)%15!=d)abort();
        Seed a{};
        for(int l=0;l<num;l++){
            int b=(usedshift[l]-head+15)%15;
            a[J[l]]=chosen[l]->pos[b]|(uint32_t(chosen[l]->neg[b])<<15);
        }
        answers.push_back(a);
        return;
    }
    const Shape &s=*chosen[i];
    int opts=i?s.available(t,h):1;
    while(opts){
        int z=low(opts);opts&=opts-1;
        usedshift[i]=z;
        pack(i+1,t|s.tail[z],h|s.head[z]);
    }
}
void shapes(int i,int a,int b){
    if(i==num){
        if(a!=127||b!=127)abort();
        pack(0,0,0);
        return;
    }
    int j=J[i];
    for(const Shape &s:bank[j][K[j]][W[j]+3]){
        if((a&s.same)||(b&s.opp))continue;
        chosen[i]=&s;
        shapes(i+1,a|s.same,b|s.opp);
    }
}
int main(){
    for(int i=0;i<=U;i++)if(wt(i)<=5)bywt[wt(i)].push_back(i);
    unsigned char r[7];
    while(fread(r,1,7,stdin)==7){
        num=d=0;
        for(int j=0;j<7;j++){
            K[j]=r[j]/8;W[j]=r[j]%8-3;
            d+=(j+1)*W[j];
            if(K[j]){J[num++]=j;build(j,K[j],W[j]);}
        }
        d=(d%15+15)%15;
        if(d<1||d>7)abort();
        stable_sort(J,J+num,[](int a,int b){return K[a]>K[b];});
        answers.clear();
        shapes(0,0,1<<(d-1));
        sort(answers.begin(),answers.end());
        if(adjacent_find(answers.begin(),answers.end())!=answers.end())abort();
        uint32_t n=answers.size();
        fwrite(&n,4,1,stdout);
        if(n)fwrite(answers.data(),sizeof(Seed),n,stdout);
    }
}
'''.replace("s.bt[a][rest]|rot(((t&1)|0),0)*0","s.bt[a][rest]")

with tempfile.TemporaryDirectory(prefix="factors15-") as tmp:
    exe=os.path.join(tmp,"census")
    subprocess.run(["g++","-std=c++17","-O3","-o",exe,"-x","c++","-"],
                   input=cpp.encode(),check=True)
    data=subprocess.run([exe],input=b"".join(keys),stdout=subprocess.PIPE,check=True).stdout
offset=0
seeds={}
for r in keys:
    n,=struct.unpack_from("=I",data,offset)
    offset+=4
    seeds[r]=list(struct.iter_unpack("=7I",memoryview(data)[offset:offset+28*n]))
    offset+=28*n
assert offset==len(data)
print("self-compatible seed census: total",sum(map(len,seeds.values())),
      "empty tasks",sum(not v for v in seeds.values()),"maximum",max(map(len,seeds.values())),flush=True)
local=Counter(sum(bool(seeds[representative(r)]) for r in p) for p in physical)
print("profiles by number of nonempty row pools:",sorted(local.items()),flush=True)

def direct(a,b,h):
    if a>b:
        a,b,h=b,a,-h
    h%=15
    if a==b:
        h=min(h,15-h)
    return (16*a+b)*15+h
pb=[[[1<<min(direct(a,b,h),direct(a^1,b^1,h)) for h in range(15)]
     for b in range(16)] for a in range(16)]

@lru_cache(None)
def pool(r):
    k=representative(r)
    u=next(u for u in (1,2,4,7) if transformed(k,u)==r)
    b=u*displacement(k)%15
    rev=b>7
    shift=-b if rev else 0
    out=[]
    for seed in seeds[k]:
        arcs=[(14,0),(15,displacement(r))]
        for j,word in enumerate(seed,1):
            a=u*j%15
            for sign in (0,1):
                bits=word>>(15*sign)&32767
                typ=2*(min(a,15-a)-1)+(sign^(a>7)^rev)
                while bits:
                    lo=bits&-bits
                    bits-=lo
                    x=lo.bit_length()-1
                    arcs.append((typ,(u*x+shift+(a if a>7 else 0))%15))
        f=0
        for (a,x),(b1,y) in combinations(arcs,2):
            f|=pb[a][b1][(y-x)%15]
        assert len(arcs)==16 and f.bit_count()==120
        out.append((f,arcs))
    return out

def verify(arr):
    W=np.zeros((121,121),dtype=np.int64)
    edge={e:i for i,e in enumerate(combinations(range(16),2),1)}
    W[:16,0]=1
    def add(a,b):
        e=edge[tuple(sorted((a,b)))]
        W[a,e]=1
        W[b,e]=-1
    for x in range(15):
        add(15,x)
        for j in range(1,8):
            add(x,(x+j)%15)
    for i,arcs in enumerate(arr):
        for h in range(15):
            for a,x in arcs:
                x=(x+h)%15
                y=15 if a>=14 else (x+1+a//2)%15
                W[16+15*i+h,edge[tuple(sorted((x,y)))]]=1-2*(a%2)
    I=np.eye(121,dtype=np.int64)
    assert np.array_equal(W@W.T,16*I)
    assert np.array_equal(abs(W)@abs(W).T,14*I+2)
    S=np.array([[0,1],[1,0]],dtype=np.int64)
    N=np.kron((W>0).astype(int),np.eye(2,dtype=int))+np.kron((W<0).astype(int),S)
    cert=15*np.eye(242,dtype=int)+1-np.kron(I,S)
    assert np.all(N.sum(0)==16) and np.all(N.sum(1)==16)
    assert np.array_equal(N@N.T,cert) and np.array_equal(N.T@N,cert)

def witness(p):
    p=sorted(p,key=lambda r:len(seeds[representative(r)]))
    def visit(i,used,arr):
        if i==7:
            return arr
        for f,arcs in pool(p[i]):
            if not used&f:
                ans=visit(i+1,used|f,arr+[arcs])
                if ans is not None:
                    return ans
        return None
    return visit(0,0,[])

tested=0
for p in physical:
    if all(seeds[representative(r)] for r in p):
        tested+=1
        arr=witness(p)
        if arr is not None:
            verify(arr)
            print("VERIFIED s=15 canonical seed arcs:",arr,flush=True)
            break
else:
    print("exhausted",tested,"locally surviving profiles; complete compatible developments: 0",flush=True)
```
