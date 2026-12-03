```python
import ctypes as ct
import itertools as it
import json
import shutil
import subprocess
import time
from pathlib import Path
from collections import Counter

root = Path("/tmp/p6_profiles_ro01hc6b")
exec((root/"stage2.py").read_text())
src = r'''
#include <cstdint>
#include <algorithm>
#include <vector>
#include <cassert>
using M=uint32_t;
using U=uint64_t;
static int pc(M x){return __builtin_popcount(x);}
static int ix(M x){return __builtin_ctz(x);}
static M bit(int i){return M(1)<<i;}
static bool good[32768];
static M repairs[32768];
static U choose[32][32];
static M pairbit(int i,int j){
    if(i<j) std::swap(i,j);
    return bit(i*(i-1)/2+j);
}
extern "C" void init(){
    int p[]={0,1,2,3,4,5};
    do{
        M avail=32767;
        for(int i=1;i<6;i++) avail^=pairbit(p[i-1],p[i]);
        for(M x=avail;;x=(x-1)&avail){
            good[x]=true;
            if(!x) break;
        }
    }while(std::next_permutation(p,p+6));
    for(M m=1;m<32768;m++)
        for(M a=m;a;a&=a-1)
            if(good[m^(a&-a)]) repairs[m]|=a&-a;
    for(int i=0;i<32;i++){
        choose[i][0]=choose[i][i]=1;
        for(int j=1;j<i;j++) choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
    }
}
struct Search{
    int L,n,b=0,h=0,need,prev[32],suffix[8]={};
    M B[7],W[32],hist[32]={},row[7],F[32],rep[32],all,isolated=0;
    int loss[32];
    std::vector<M> classes,opts[7];
    U *cnt,*lcnt;
    M *witness;
    bool found=false;
    M pack(M act){
        int a[6],k=0;
        M code=0;
        for(;act;act&=act-1){
            int u=ix(act);
            for(int j=0;j<k;j++)
                if(F[u]&bit(a[j])) code|=pairbit(k,j);
            a[k++]=u;
        }
        return code;
    }
    void mark(int a,int b){rep[a]|=bit(b);rep[b]|=bit(a);}
    bool outside(M O){
        M inside=all^O,act=0;
        for(M q=inside;q;q&=q-1)
            if(F[ix(q)]&inside) act|=q&-q;
        int k=pc(act);
        if(k>8) return false;
        if(k<=6){
            M code=pack(act);
            if(good[code]) return true;
            M can=repairs[code];
            if(can){
                int a[6],i=0;
                for(M q=act;q;q&=q-1){
                    int u=ix(q);
                    for(int j=0;j<i;j++) if(can&pairbit(i,j)) mark(a[j],u);
                    a[i++]=u;
                }
            }
        }else{
            for(M q=act;q;q&=q-1){
                int u=ix(q);
                M nb=F[u]&act;
                if(nb&(nb-1)) continue;
                int v=ix(nb);
                M left=act^bit(u);
                if((F[v]&act)==bit(u)) left^=nb;
                if(pc(left)<=6 && good[pack(left)]) mark(u,v);
            }
        }
        return false;
    }
    int assess(int D){
        // A repair has four outsiders. At most 11 F-edges remain inside.
        int lim=39-D;
        if(lim<0) return 0;
        M pool=0;
        std::fill(rep,rep+n,0);
        for(int i=0;i<n;i++){
            loss[i]=7-pc(F[i]);
            if(loss[i]<=lim) pool|=bit(i);
        }
        for(M a=pool;a;){
            M A=a&-a;a-=A; int u=ix(A),l1=loss[u];
            for(M b=a;b;){
                M B1=b&-b;b-=B1; int v=ix(B1);
                int l2=l1+loss[v]+pc(F[v]&A);
                if(l2>lim) continue;
                M S=A|B1;
                for(M c=b;c;){
                    M C=c&-c;c-=C; int w=ix(C);
                    int l3=l2+loss[w]+pc(F[w]&S);
                    if(l3>lim) continue;
                    M T=S|C;
                    for(M d=c;d;d&=d-1){
                        int x=ix(d);
                        if(l3+loss[x]+pc(F[x]&T)<=lim && outside(T|bit(x))) return -1;
                    }
                }
            }
        }
        int r=0;
        for(int i=0;i<n;i++) r+=pc(rep[i]);
        return r/2;
    }
    void end(int q){
        int D=28-b+h+q;
        F[7]=127;
        for(int i=0;i<7;i++) F[i]=128|(127&~(B[i]|bit(i)))|(row[i]<<8);
        for(int j=0;j<L;j++) F[8+j]=hist[j]|(W[j]<<8);
        int r=assess(D);
        U weight=1;
        for(M g:classes){
            int left=pc(g),run=0; M old=~M(0);
            for(;g;g&=g-1){
                M x=hist[ix(g)];
                if(x!=old && run){
                    weight*=choose[left][run];left-=run;run=0;
                }
                old=x;run++;
            }
        }
        cnt[64*D+r+1]++;
        lcnt[64*D+r+1]+=weight;
        if(r==D){found=true;std::copy(F,F+n,witness);}
    }
    void rec(int i,int q,M missing){
        if(found || q+suffix[i]<need || pc(missing)>7-i) return;
        if(i==7){end(q);return;}
        for(M R:opts[i]){
            int k=pc(R);
            if(q+k+suffix[i+1]<need) continue;
            bool ok=true;
            for(M a=R;a;a&=a-1){
                int j=ix(a),p=prev[j];
                if(pc(W[j])+pc(hist[j])>=7 ||
                   (p>=0 && hist[p]==hist[j] && !(R&bit(p)))){ok=false;break;}
            }
            if(!ok) continue;
            row[i]=R;
            for(M a=R;a;a&=a-1) hist[ix(a)]|=bit(i);
            rec(i+1,q+k,missing&~R);
            for(M a=R;a;a&=a-1) hist[ix(a)]^=bit(i);
        }
    }
    Search(int len,const M *ba,const M *wa,int nr,const M *rr,U *counts,U *weighted,M *wit):
          L(len),n(len+8),cnt(counts),lcnt(weighted),witness(wit){
        assert(n<32);
        all=bit(n)-1;
        std::copy(ba,ba+7,B);std::copy(wa,wa+L,W);
        for(int i=0;i<7;i++) b+=pc(B[i]);
        b/=2;
        for(int j=0;j<L;j++){
            h+=pc(W[j]);
            if(!W[j]) isolated|=bit(j);
            prev[j]=-1;
            for(int p=j-1;p>=0;p--) if(W[p]==W[j]){prev[j]=p;break;}
            if(prev[j]<0){
                M g=bit(j);
                for(int p=j+1;p<L;p++) if(W[p]==W[j]) g|=bit(p);
                classes.push_back(g);
            }
        }
        h/=2;need=std::max(0,9+b-h);
        if(need>14 || pc(isolated)>7) return;
        for(int i=6;i>=0;i--){
            int maxk=0;
            for(int j=0;j<nr;j++){
                M r=rr[j];
                if(pc(r)>pc(B[i])) continue;
                bool ok=true;
                for(M q=r;q;q&=q-1) if(pc(W[ix(q)])==7) ok=false;
                if(ok){opts[i].push_back(r);maxk=std::max(maxk,pc(r));}
            }
            suffix[i]=suffix[i+1]+maxk;
        }
        rec(0,0,isolated);
    }
};
extern "C" int run(int L,const M *ba,const M *wa,int nr,const M *rr,U *cnt,U *lc,M *wit){
    Search s(L,ba,wa,nr,rr,cnt,lc,wit);
    return s.found;
}
'''
compiler=shutil.which("c++") or shutil.which("g++")
libfile=root/"d7.so"
subprocess.run([compiler,"-O3","-std=c++17","-shared","-fPIC","-x","c++","-","-o",str(libfile)],
               input=src,text=True,check=True)
driver=r'''
import ctypes as ct
import itertools as it
import json
import time
from collections import Counter
from pathlib import Path

root=Path("/tmp/p6_profiles_ro01hc6b")
exec((root/"stage2.py").read_text())
lib=ct.CDLL(str(root/"d7.so"))
M=ct.c_uint32
U=ct.c_uint64
P=ct.POINTER
lib.run.argtypes=[ct.c_int,P(M),P(M),ct.c_int,P(M),P(U),P(U),P(M)]
lib.init()
def arr(a): return (M*len(a))(*a)

def certify(f):
    old=ct.CDLL("/tmp/p6m10_wx4mu0ab/check.so")
    old.witness.argtypes=[ct.c_int,P(U),ct.c_int,ct.c_int,P(ct.c_int)]
    n=len(f); s=n-10; F=(U*n)(*f); out=(ct.c_int*n)()
    assert not old.witness(n,F,-1,-1,out)
    edges=list((i,j) for i in range(n) for j in range(i+1,n) if f[i]>>j&1)
    print("WITNESS n,s,D,F",n,s,len(edges),edges)
    for x,y in edges:
        assert old.witness(n,F,x,y,out)
        c,p=list(out[:s]),list(out[s:s+6])
        assert len(set(c+p))==s+6
        req=list(it.combinations(c,2))+list(it.product(c,p))+list(zip(p,p[1:]))
        assert all(not(f[i]>>j&1) or {i,j}=={x,y} for i,j in req)
        print((x,y),c,p)

def batch(seconds):
    gs=ashapes()
    wt=list(wshapes())
    dest=root/"d7counts"
    dest.mkdir(exist_ok=True)
    t0=time.monotonic()
    done=0
    for key,f,rows in wt:
        file=dest/("_".join(map(str,key))+".json")
        if file.exists(): continue
        cache={}
        ct1=(U*4096)(); ct2=(U*4096)()
        wit=(M*(8+len(f)))()
        F,R=arr(f),arr(rows)
        for B in gs:
            if fastprofile(B,f,rows,cache) is None: continue
            if lib.run(len(f),arr(B),F,len(rows),R,ct1,ct2,wit):
                certify(list(wit))
                return
        data=[[i//64,i%64-1,int(a),int(ct2[i])] for i,a in enumerate(ct1) if a]
        file.write_text(json.dumps(data))
        done+=1
        if time.monotonic()-t0>=seconds: break
    agg=Counter(); weighted=Counter(); bys=Counter(); best=(-1,None)
    files=list(dest.glob("*.json"))
    for file in files:
        e,z,a,b,c=map(int,file.stem.split("_"));s=z+a+b+c
        for D,r,num,wnum in json.loads(file.read_text()):
            k="contains" if r==-1 else "saturated" if r==D else "fails"
            agg[k]+=num;weighted[k]+=wnum;bys[s,k]+=num
            if D==37 and r>best[0]: best=(r,(s,file.stem))
    print("W completed",len(files),"/",len(wt),"new",done,"elapsed",round(time.monotonic()-t0,1))
    print("canonical",dict(agg),"labelled W",dict(weighted),"best repairs at D=37",best)
    if len(files)==len(wt):
        print("by s (contains, fails, saturated)",[(s,*(bys[s,k] for k in ("contains","fails","saturated")))
                for s in sorted({s for s,k in bys})])
'''
(root/"driver7.py").write_text(driver)
exec(driver)
batch(180)
```
