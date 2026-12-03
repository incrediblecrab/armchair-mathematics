```python
import hashlib
import shutil
import subprocess
import tempfile
from itertools import product
from math import comb
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching, maximum_flow

def make_pairs(path):
    pc = np.array([z.bit_count() for z in range(1024)], np.int16)
    lev = [np.flatnonzero(pc == k).astype(np.int32) for k in range(11)]
    def wt(c):
        return comb(10, c[0])*comb(10, c[2])
    def flags(c):
        x,m,y = c
        return (x >= 6 and y+(m>>1).bit_count() <= 5,
                x+(m&3).bit_count() >= 7 and y <= 4)
    def bad(c,d):
        x,m,y = c
        X,M,Y = d
        i = max(0,x+X-10)+(m&M).bit_count()+max(0,y+Y-10)
        return min(i,23-x-X-y-Y-m.bit_count()-M.bit_count()+i)<2
    cells = list(product(range(11),range(8),range(11)))
    A = [c for c in cells if flags(c)==(True,False)]
    B = [c for c in cells if flags(c)==(False,True)]
    W = 356664
    s = len(A)+len(B)
    arcs = [(i,j) for i,b in enumerate(B) for j,a in enumerate(A) if bad(b,a)]
    ed = ([(s,i,wt(b)) for i,b in enumerate(B)] +
          [(len(B)+j,s+1,wt(a)) for j,a in enumerate(A)] +
          [(i,len(B)+j,W+1) for i,j in arcs])
    r,c,f = zip(*ed)
    fl = maximum_flow(coo_matrix((f,(r,c)),shape=(s+2,s+2),dtype=np.int32).tocsr(),s,s+1)
    assert fl.flow_value == W
    def layout(side):
        data = [(lev[x][:,None] | (m<<10) | (lev[y][None,:]<<13)).ravel() for x,m,y in side]
        return np.cumsum([0]+[len(a) for a in data[:-1]],dtype=np.int32), np.concatenate(data)
    ob,mb = layout(B)
    oa,ma = layout(A)
    rng = np.random.default_rng(23202)
    tabs = {}
    def tab(x,X):
        if (x,X) not in tabs:
            ok = pc[lev[x][:,None]&lev[X][None,:]] == max(0,x+X-10)
            tabs[x,X] = np.nonzero(ok)[1].astype(np.int32).reshape(len(lev[x]),-1)
        return tabs[x,X]
    rows,cols = [],[]
    F=fl.flow.tocsr()
    for i,j in arcs:
        f=int(F[i,len(B)+j])
        if f<=0: continue
        for rev in (False,True):
            b,a,bo,ao=(A[j],B[i],oa[j],ob[i]) if rev else (B[i],A[j],ob[i],oa[j])
            x,m,y=b
            X,M,Y=a
            t1,t2=tab(x,X),tab(y,Y)
            ids=np.arange(wt(b),dtype=np.int32)
            h,k=ids//len(lev[y]),ids%len(lev[y])
            for _ in range((5*f+wt(b)-1)//wt(b)):
                a1=t1[h,rng.integers(t1.shape[1],size=len(h),dtype=np.int32)]
                a2=t2[k,rng.integers(t2.shape[1],size=len(k),dtype=np.int32)]
                u,v=ids+bo,ao+a1*len(lev[Y])+a2
                rows.append(v if rev else u)
                cols.append(u if rev else v)
    rr,cc=np.concatenate(rows),np.concatenate(cols)
    del rows,cols
    G=coo_matrix((np.ones(len(rr),np.bool_),(rr,cc)),shape=(W,W)).tocsr()
    mate=maximum_bipartite_matching(G,perm_type="column")
    assert np.array_equal(np.sort(mate),np.arange(W))
    def prof(z):
        return (9*((z>>2)&524287)+3*(2-pc[z&3])+pc[z>>21]).astype(np.int32)
    key,n=np.unique((prof(mb).astype(np.int64)<<32)|prof(ma[mate]),return_counts=True)
    records=np.column_stack((key>>32,key&0xffffffff,n)).astype("<u4")
    print("verified initial integral flow",int(n.sum()),"digest",
          hashlib.sha256(records.tobytes()).hexdigest(),flush=True)
    records.tofile(path)

source=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
constexpr int L=19,Z=1<<L,M=Z-1,N=9*Z,P=1224392,INF=INT_MAX;
int cut[Z][20],down_[N],inv[N],own[N],best[N];
uint8_t ranks[Z],cat[N],wt[N],remaining[N],used[N],D7[128][128];
vector<int> order_;
struct G{int a,b,w,deg;};
struct Slot{int a,b;vector<int> out;};
vector<Slot> slots;
vector<int> paired,common;
mt19937 rng(230205);
inline bool bad(int i,int j){
    int z=i/9,w=j/9;
    int a=z&127,b=w&127,c=(z>>7)&127,d=(w>>7)&127;
    int h=ranks[a]+ranks[b]-7;
    int D=max((int)D7[a][b],h+D7[c][d]);
    h+=ranks[c]+ranks[d]-7;
    // The top chunk has five bits: two trailing zero steps cannot increase its maximum.
    D=max(D,h+D7[z>>14][w>>14]);
    return D<max(i%9/3+j%9/3, i%3+j%3+ranks[z]+ranks[w]-L);
}
bool directBad(int i,int j){
    int h=0,D=0,z=i/9,w=j/9;
    for(int k=0;k<L;k++){h+=((z>>k)&1)+((w>>k)&1)-1;D=max(D,h);}
    return D<i%9/3+j%9/3 || D+L-ranks[z]-ranks[w]<i%3+j%3;
}
inline int cap(int z,int u,int v,int U,int V,int k){
    int d=max(u+U,v+V+ranks[z]+k-L)-1;
    if(d<0||k>L-ranks[z]+d)return -1;
    return cut[(M^z)|cut[z][min(d,(int)ranks[z])]][k];
}
inline int meet(int a,int b){
    int ans=0;
    while(a!=b){
        int p=a&-a,q=b&-b;
        ans|=max(p,q);a^=p;b^=q;
    }
    return ans|a;
}
using Bounds=array<int,180>;
void bounds(Bounds& c,int i,bool init){
    int z=i/9,u=i%9/3,v=i%3;
    for(int uv=0;uv<9;uv++)for(int k=0;k<20;k++){
        int& b=c[uv*20+k];
        if(!init&&b<0)continue;
        int t=cap(z,u,v,uv/3,uv%3,k);
        b=init||t<0?t:meet(t,b);
    }
}
int repair(int i){
    int v=best[i];
    if(v==INF||remaining[order_[v]])return v;
    int ans=remaining[i]?own[i]:INF,z=i/9;
    for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1){
        int j=i+9*(bits&-bits);
        if(best[j]<ans)ans=min(ans,repair(j));
    }
    return best[i]=ans;
}
int first(const Bounds& c){
    int ans=INF;
    for(int p=0;p<180;p++)if(c[p]>=0){
        int j=9*c[p]+p/20;
        if(best[j]<ans)ans=min(ans,repair(j));
    }
    return ans==INF?-1:order_[ans];
}
inline int pick(int n){return ((uint64_t)rng()*n)>>32;}
bool fitsOut(int x,const Slot& g){
    for(int j:g.out)if(!bad(x,j))return false;
    return true;
}
long long swapA=0,swapB=0,ejects=0;
bool swapInsert(int x,int h,bool flipB,int tries){
    if(h<0)return false;
    Slot& g=slots[h];
    const auto& pool=g.b<0?common:paired;
    for(int t=0;t<tries;t++){
        int k=pool[pick(pool.size())];if(k==h)continue;
        Slot& f=slots[k];
        int u=flipB?g.b:g.a,v=flipB?f.b:f.a;
        if(!bad(x,v))continue;
        int otherG=flipB?g.a:g.b,otherF=flipB?f.a:f.b;
        if((otherG>=0&&!bad(v,otherG))||(otherF>=0&&!bad(u,otherF)))continue;
        if(!fitsOut(v,g)||!fitsOut(u,f))continue;
        if(flipB){swap(g.b,f.b);++swapB;}else{swap(g.a,f.a);++swapA;}
        g.out.push_back(x);return true;
    }
    return false;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int z=0;z<Z;z++){
        ranks[z]=__builtin_popcount((unsigned)z);unsigned t=z;
        for(int k=0;k<=L;k++){cut[z][k]=z^t;t&=t-1;}
    }
    for(int a=0;a<128;a++)for(int b=0;b<128;b++){
        int h=0,D=0;
        for(int k=0;k<7;k++){h+=((a>>k)&1)+((b>>k)&1)-1;D=max(D,h);}
        D7[a][b]=D;
    }
    vector<G> groups;
    for(int i=0;i<N;i++){
        int z=i/9,u=i%9/3,v=i%3;
        bool A=2-u+ranks[z&255]>=6&&ranks[z>>9]+v<=5;
        bool B=2-u+ranks[z&1023]>=7&&ranks[z>>11]+v<=4;
        wt[i]=(1+(u==1))*(1+(v==1));
        cat[i]=A+2*B;
        if(directBad(i,i)){assert(!A&&!B);cat[i]=4;}
        if(!cat[i]){order_.push_back(i);remaining[i]=down_[i]=wt[i];}
        if(cat[i]==3)groups.push_back({i,-1,wt[i],0});
    }
    FILE* f=fopen("pairs.bin","rb");assert(f);
    int t[3];
    while(fread(t,4,3,f)==3){
        int b=t[0],a=t[1],w=t[2];
        assert(cat[a]==1 &&cat[b]==2 &&directBad(a,b));
        used[a]+=w;used[b]+=w;groups.push_back({a,b,w,0});
    }
    fclose(f);
    for(int i=0;i<N;i++)if(cat[i]==1||cat[i]==2)assert(used[i]==wt[i]);
    fill(used,used+N,0);
    for(int r=0;r<L;r++)for(int z=Z-1;z>=0;--z){
        if(ranks[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1))||(z&(b<<1)))continue;
        for(int uv=0;uv<9;uv++)down_[9*z+uv]+=down_[9*(z+b)+uv];
    }
    long long edges=0;
    for(auto& g:groups){
        Bounds c;bounds(c,g.a,true);if(g.b>=0)bounds(c,g.b,false);
        for(int p=0;p<180;p++)if(c[p]>=0){
            int id=9*c[p]+p/20;
            g.deg+=down_[id];inv[id]+=g.w;
        }
        edges+=(long long)g.w*g.deg;
    }
    // Transpose the entire dominance summation, in reverse operation order.
    for(int r=L-1;r>=0;--r)for(int z=0;z<Z;++z){
        if(ranks[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1))||(z&(b<<1)))continue;
        for(int uv=0;uv<9;uv++)inv[9*(z+b)+uv]+=inv[9*z+uv];
    }
    long long check=0;
    for(int i:order_)check+=(long long)inv[i]*wt[i];
    assert(check==edges);
    sort(order_.begin(),order_.end(),[](int a,int b){return inv[a]!=inv[b]?inv[a]<inv[b]:a<b;});
    sort(groups.begin(),groups.end(),[](G a,G b){
        return a.deg!=b.deg?a.deg<b.deg:(a.a!=b.a?a.a<b.a:a.b<b.b);
    });
    fill(own,own+N,INF);
    for(int k=0;k<(int)order_.size();k++)own[order_[k]]=k;
    for(int i=N-1;i>=0;i--){
        int z=i/9,ans=own[i];
        for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1)
            ans=min(ans,best[i+9*(bits&-bits)]);
        best[i]=ans;
    }
    printf("weighted joint-slot edges %lld; outsider eligible slot cost min/median/max %d/%d/%d\n",
           edges,inv[order_.front()],inv[order_[order_.size()/2]],inv[order_.back()]);
    slots.reserve(P);
    for(auto g:groups){
        Bounds base;bounds(base,g.a,true);if(g.b>=0)bounds(base,g.b,false);
        while(g.w){
            int w=g.w; Bounds c=base;vector<int> os;
            for(;;){
                int j=first(c);if(j<0)break;
                w=min(w,(int)remaining[j]);os.push_back(j);bounds(c,j,false);
            }
            for(int j:os)remaining[j]-=w;
            for(int k=0;k<w;k++){
                (g.b<0?common:paired).push_back(slots.size());
                slots.push_back({g.a,g.b,os});
            }
            g.w-=w;
        }
    }
    assert(slots.size()==P);
    vector<int> pend;
    for(int i:order_)for(int k=0;k<remaining[i];++k)pend.push_back(i);
    printf("joint-degree greedy residual %zu at %.2fs\n",pend.size(),sec());
    for(int pass=0;!pend.empty()&&sec()<220;pass++){
        shuffle(pend.begin(),pend.end(),rng);
        vector<int> next;
        int prevSize=pend.size();
        for(int idx=0;idx<(int)pend.size();idx++){
            if(idx%32==0&&sec()>220){next.insert(next.end(),pend.begin()+idx,pend.end());break;}
            int x=pend[idx],prev=-1;
            for(int step=0;step<min(16,3+pass);step++){
                int ea=-1,eb=-1,eh=-1,ep=-1;
                long long bestScore=-1;
                int tries=min(3600LL,max(64LL,(long long)(32+min(pass,20)*4)*P/max(1,inv[x])));
                for(int s=0;s<tries;s++){
                    int h=pick(P);if(h==prev)continue;
                    Slot& g=slots[h];
                    bool fa=bad(x,g.a),fb=g.b<0||bad(x,g.b);
                    if(!fa||!fb){
                        if(fa==fb)continue;
                        int& opt=!fa?ea:eb;
                        if(opt<0 && fitsOut(x,g))opt=h;
                        continue;
                    }
                    int pos=-1;
                    for(int j=0;j<(int)g.out.size();j++)if(!bad(x,g.out[j])){
                        if(pos>=0){pos=-2;break;}pos=j;
                    }
                    if(pos==-1){g.out.push_back(x);x=-1;break;}
                    if(pos<0||g.out[pos]==x)continue;
                    int y=g.out[pos];
                    long long score=(long long)(1+inv[y])*(16+pick(240));
                    if(score>bestScore){bestScore=score;eh=h;ep=pos;}
                }
                if(x<0)break;
                if(swapInsert(x,ea,false,96)||swapInsert(x,eb,true,96)){x=-1;break;}
                if(eh<0)break;
                swap(x,slots[eh].out[ep]);prev=eh;++ejects;
            }
            if(x>=0)next.push_back(x);
        }
        pend.swap(next);
        if(pass<10||pass%10==0||pend.empty()||sec()>218)
            printf("pass %d residual %zu (gain %d), A/B swaps %lld/%lld ejections %lld time %.2f\n",
                   pass+1,pend.size(),prevSize-(int)pend.size(),swapA,swapB,ejects,sec());
    }
    f=fopen("cert.bin","wb");assert(f);
    long long pairs=0;int maxlen=0;
    for(auto& g:slots){
        vector<int> ids{g.a};if(g.b>=0)ids.push_back(g.b);
        ids.insert(ids.end(),g.out.begin(),g.out.end());
        int len=ids.size();maxlen=max(maxlen,len);
        assert(fwrite(&len,4,1,f)==1 && fwrite(ids.data(),4,len,f)==ids.size());
        for(int i=0;i<len;i++){
            int id=ids[i];assert(cat[id]!=4 && ++used[id]<=wt[id]);
            for(int j=0;j<i;j++){assert(directBad(id,ids[j]));pairs++;}
        }
    }
    fclose(f);
    fill(remaining,remaining+N,0);
    for(int i:pend){assert(cat[i]==0);remaining[i]++;}
    int residualProfiles=0,eligible=0;
    for(int i=0;i<N;i++)if(cat[i]!=4){
        ++eligible;assert(used[i]+remaining[i]==wt[i]);residualProfiles+=remaining[i]>0;
    }
    printf("independent verification: eligible profiles %d, unit groups/cost %zu, checked pairs %lld, max length %d, uncovered units/profiles %zu/%d\n",
           eligible,slots.size(),pairs,maxlen,pend.size(),residualProfiles);
}
'''
with tempfile.TemporaryDirectory(prefix="joint23-",dir=".") as d:
    work=Path(d).resolve()
    make_pairs(work/"pairs.bin")
    (work/"joint.cpp").write_text(source)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++17","joint.cpp","-o","joint"],cwd=work,check=True)
    subprocess.run([str(work/"joint")],cwd=work,check=True,timeout=255)
    with (work/"cert.bin").open("rb") as f:
        print("SHA256 of unit groups (little-endian uint32 length then IDs):",
              hashlib.file_digest(f,"sha256").hexdigest())
```
