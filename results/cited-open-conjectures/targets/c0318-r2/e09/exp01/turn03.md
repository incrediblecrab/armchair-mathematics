```python
from pathlib import Path
from itertools import product, combinations
import hashlib, shutil, subprocess, tempfile
import numpy as np

# Every run is self-contained; no files from turns 1 or 2 are needed.
w = Path(tempfile.mkdtemp(prefix="three_star_15_", dir=".")).resolve()
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
struct M { U l=0,h=0; };
M operator|(M a,M b){return {a.l|b.l,a.h|b.h};}
bool hit(M a,M b){return (a.l&b.l)||(a.h&b.h);}
bool eq(M a,M b){return a.l==b.l && a.h==b.h;}
template<class T> void save(const char* name,const vector<T>&v){
    ofstream f(name,ios::binary);f.write((const char*)v.data(),v.size()*sizeof(T));assert(f.good());
}
mt19937 rng(150567);
vector<M>T;
vector<unsigned char>typ,locked;
vector<int>row,cols[2],owner;
vector<array<int,2>>P;
int critical[2][2]={{85430,244474},{207884,635690}},fans[2]={326129,362869};
struct Index{
    int n,nb;vector<array<U,90>> bits;vector<U> allow;
    Index(const vector<M>&v):n(v.size()),nb((n+63)/64),bits(nb),allow(nb,~U(0)){
        if(n%64)allow.back()=(U(1)<<(n%64))-1;
        for(int i=0;i<n;++i){
            U b=U(1)<<(i%64);
            for(U x=v[i].l;x;x&=x-1)bits[i/64][__builtin_ctzll(x)]|=b;
            for(U x=v[i].h;x;x&=x-1)bits[i/64][64+__builtin_ctzll(x)]|=b;
        }
    }
    template<class Fn>int walk(M m,int quota,Fn fn)const{
        if(!n)return 0;
        int ds[32],nd=0,p=rng()%nb,k=0;
        for(U x=m.l;x;x&=x-1)ds[nd++]=__builtin_ctzll(x);
        for(U x=m.h;x;x&=x-1)ds[nd++]=64+__builtin_ctzll(x);
        for(int h=0;h<nb;++h){
            U ok=allow[p];
            if(ok){
                const U*z=bits[p].data();U bad=0;
                for(int d=0;d<nd;++d)bad|=z[ds[d]];
                ok&=~bad;
                while(ok){
                    int j=64*p+__builtin_ctzll(ok);ok&=ok-1;++k;
                    if(fn(j)||k==quota)return k;
                }
            }
            if(++p==nb)p=0;
        }
        return k;
    }
    template<class Fn>void sample(M m,int rounds,Fn fn)const{
        for(int r=0;r<rounds;++r)
            if(walk(m,5,[&](int j){fn(j);return false;})<5)break;
    }
    void remove(int i){allow[i/64]&=~(U(1)<<(i%64));}
};
struct HK{
    vector<vector<int>>e;vector<int>L,R,d,it;int lim;
    HK(int n):e(n),L(n,-1),R(n,-1),d(n),it(n){}
    bool layer(){
        fill(d.begin(),d.end(),-1);queue<int>q;lim=INT32_MAX;
        for(int i=0;i<(int)L.size();++i)if(L[i]<0){q.push(i);d[i]=0;}
        while(!q.empty()){
            int u=q.front();q.pop();if(d[u]>=lim)continue;
            for(int j:e[u]){
                int v=R[j];
                if(v<0)lim=d[u]+1;
                else if(d[v]<0){d[v]=d[u]+1;q.push(v);}
            }
        }
        return lim<INT32_MAX;
    }
    bool aug(int u){
        for(int&k=it[u];k<(int)e[u].size();++k){
            int j=e[u][k],v=R[j];
            if(v<0 ? d[u]+1==lim : d[v]==d[u]+1 && aug(v)){
                L[u]=j;R[j]=u;return true;
            }
        }
        d[u]=-1;return false;
    }
    void run(){
        while(layer()){
            fill(it.begin(),it.end(),0);
            for(int i=0;i<(int)L.size();++i)if(L[i]<0)aug(i);
        }
    }
};
void owners(){
    owner.assign(T.size(),-1);
    for(int r=0;r<(int)row.size();++r)for(int s=0;s<2;++s){
        int id=P[r][s];
        if(id>=0 && id!=row[r]){assert(owner[id]<0);owner[id]=r;}
    }
}
int match(int s,int rounds){
    owners();
    vector<int>ri,ci,pos(T.size(),-1);
    for(int r=0;r<(int)row.size();++r)if(!locked[r] && !(typ[row[r]]&(1<<s)))ri.push_back(r);
    for(int id:cols[s])if(owner[id]<0 || !locked[owner[id]])ci.push_back(id);
    assert(ri.size()==ci.size());
    shuffle(ri.begin(),ri.end(),rng);shuffle(ci.begin(),ci.end(),rng);
    int n=ri.size();vector<M>rm(n),cm(n);HK g(n);
    for(int i=0;i<n;++i){cm[i]=T[ci[i]];pos[ci[i]]=i;}
    for(int i=0;i<n;++i){
        int r=ri[i],o=P[r][1-s],id=P[r][s];
        rm[i]=T[row[r]];if(o>=0)rm[i]=rm[i]|T[o];
        if(id>=0){
            int j=pos[id];assert(j>=0 && g.R[j]<0 && !hit(rm[i],cm[j]));
            g.L[i]=j;g.R[j]=i;
        }
    }
    int holes=count(g.L.begin(),g.L.end(),-1);
    if(!holes)return 0;
    Index cx(cm),rx(rm);
    for(int i=0;i<n;++i)cx.sample(rm[i],rounds,[&](int j){g.e[i].push_back(j);});
    for(int j=0;j<n;++j)rx.sample(cm[j],rounds,[&](int i){g.e[i].push_back(j);});
    g.run();
    for(int i=0;i<n;++i)P[ri[i]][s]=g.L[i]<0?-1:ci[g.L[i]];
    return count(g.L.begin(),g.L.end(),-1);
}
// Plant a mutually disjoint triple for a row that was hard in a one-sided matching.
// Only steal from unlocked rows; repair those holes with the next matching.
void plant(const vector<int>&bad){
    owners();vector<M> cm[2];vector<int> pos(T.size(),-1);
    for(int s=0;s<2;++s)for(int id:cols[s]){
        pos[id]=cm[s].size();cm[s].push_back(T[id]);
    }
    Index idx[2]={Index(cm[0]),Index(cm[1])};
    for(int s=0;s<2;++s)for(int id:cols[s])
        if(owner[id]>=0 && locked[owner[id]])idx[s].remove(pos[id]);
    int planted=0;
    for(int r:bad){
        int q=row[r];array<int,2> pair={-1,-1};
        auto find_other=[&](int s,int x){
            int o=1-s,y=-1;
            idx[o].walk(T[q]|T[x],1,[&](int j){y=cols[o][j];return true;});
            if(y<0)return false;
            pair[s]=x;pair[o]=y;return true;
        };
        bool ok=false;
        if(typ[q]&3){
            int s=(typ[q]&1)?0:1;ok=find_other(s,q);
        }else{
            for(int s=0;s<2 && !ok;++s)if(P[r][s]>=0)ok=find_other(s,P[r][s]);
            for(int pass=0;pass<4 && !ok;++pass){
                int s=pass%2;
                idx[s].walk(T[q],pass<2?64:4096,[&](int j){
                    ok=find_other(s,cols[s][j]);return ok;
                });
            }
        }
        if(!ok)continue;
        for(int s=0;s<2;++s){
            int old=P[r][s];
            if(old>=0 && old!=q){assert(owner[old]==r);owner[old]=-1;}
        }
        for(int s=0;s<2;++s){
            int x=pair[s];
            if(x!=q){
                int prev=owner[x];
                if(prev>=0){assert(!locked[prev] && P[prev][s]==x);P[prev][s]=-1;}
                owner[x]=r;idx[s].remove(pos[x]);
            }
        }
        P[r]=pair;locked[r]=1;++planted;
    }
    cout<<"planted "<<planted<<"/"<<bad.size()<<endl;
}
int main(){
    M edge[15][15]{},fan[15]{};int d=0;
    for(int i=0;i<15;++i)for(int j=i+2;j<15;++j)if(i||j!=14){
        M b=d<64?M{U(1)<<d,0}:M{0,U(1)<<(d-64)};++d;
        edge[i][j]=b;fan[i]=fan[i]|b;fan[j]=fan[j]|b;
    }
    assert(d==90);
    vector<M>dp[15][15];
    for(int t=1;t<15;++t)for(int i=0;i+t<15;++i){
        int j=i+t;
        if(t==1)dp[i][j].push_back({});
        for(int k=i+1;k<j;++k){
            M side=edge[i][k]|edge[k][j];
            for(M a:dp[i][k])for(M b:dp[k][j])dp[i][j].push_back(a|b|side);
        }
    }
    T.swap(dp[0][14]);assert(T.size()==742900);
    assert(eq(T[fans[0]],fan[5]) && eq(T[fans[1]],fan[7]));
    for(int i=0;i<(int)T.size();++i){
        int k=hit(T[i],edge[1][14])+2*hit(T[i],edge[0][2])+4*hit(T[i],edge[5][7]);
        typ.push_back(k);
        if(k>=4 && i!=fans[0] && i!=fans[1]){
            row.push_back(i);P.push_back({k&1?i:-1,k&2?i:-1});
        }
        for(int s=0;s<2;++s)if(k==(1<<s) && i!=critical[0][s] && i!=critical[1][s])
            cols[s].push_back(i);
    }
    assert(row.size()==208010 && cols[0].size()==149224 && cols[1].size()==149224);
    for(auto &c:cols)shuffle(c.begin(),c.end(),rng);
    locked.resize(row.size());
    save("words.bin",T);save("types.bin",typ);save("rows.bin",row);
    for(int pass=0;pass<12;++pass){
        int a=match(0,pass<3?6:9),b=match(1,pass<3?6:9);
        vector<int>bad;
        for(int r=0;r<(int)row.size();++r)if(P[r][0]<0 || P[r][1]<0)bad.push_back(r);
        cout<<"pass "<<pass<<" holes A,B="<<a<<","<<b<<" incomplete rows="<<bad.size()<<endl;
        save("positions.bin",P);
        if(bad.empty())return 0;
        if(bad.size()<=16){cout<<"incomplete C IDs:";for(int r:bad)cout<<" "<<row[r];cout<<endl;}
        shuffle(bad.begin(),bad.end(),rng);plant(bad);
    }
    return 0;
}
'''
(w/"pack.cpp").write_text(src)
subprocess.run([shutil.which("g++"), "-std=c++17", "-O3", "pack.cpp", "-o", "pack"],
               cwd=w, check=True)
subprocess.run(["./pack"], cwd=w, check=True)
W = np.fromfile(w/"words.bin", dtype="<u8").reshape(-1,2)
typ = np.fromfile(w/"types.bin", dtype=np.uint8)
rows = np.fromfile(w/"rows.bin", dtype="<i4")
P = np.fromfile(w/"positions.bin", dtype="<i4").reshape(-1,2)
if (P<0).any():
    print("Incomplete packing; no branch bound claimed.")
else:
    fans = [326129,362869]
    crit = [(85430,244474),(207884,635690)]
    bins = np.column_stack([rows,P]).astype("<i4")
    for s in (1,2):
        bins[bins[:,s]==rows,s] = -1
    bins = np.vstack([bins, [[a,b,-1] for a,b in crit], [[f,-1,-1] for f in fans]]).astype("<i4")
    ids = bins[bins>=0]
    assert np.array_equal(np.sort(ids),np.flatnonzero(typ))
    assert np.unique(W.view("V16")).size == len(W) == 742900
    def meet(x,y):
        return np.any(W[x]&W[y],axis=-1)
    for i,j in combinations(range(3),2):
        x,y=bins[:,i],bins[:,j]
        use=(x>=0)&(y>=0)
        assert not meet(x[use],y[use]).any()
    assert len(bins)==208014
    np.save(w/"verified_bins.npy",bins)
    print("Verified bin sizes 1,2,3:",np.bincount((bins>=0).sum(axis=1))[1:].tolist())
    print("SHA256, signed little-endian int32 bin triples:",hashlib.sha256(bins.tobytes()).hexdigest())
    core=bins[:-4]; ncrit=compatible=closed=0
    for p in product([None,fans[0]],[None,fans[1]],[None,*crit[0]],[None,*crit[1]]):
        sel=[x for x in p if x is not None]
        if len(sel)<3:continue
        ncrit+=1
        if not all(meet(i,j) for i,j in combinations(sel,2)):continue
        compatible+=1
        budget=len(sel)-3
        ok=core>=0
        for x in sel:ok &= meet(x,core)
        cnt=ok.sum(axis=1)
        empty=np.flatnonzero(cnt==0)
        cert=empty[:budget+1]
        print("selection",sel,"miss budget",budget,"empty",len(empty),"single-choice",int((cnt==1).sum()),
              "empty certificate (C-row ID, bin):",[(int(rows[i]),core[i].tolist()) for i in cert])
        if len(empty)>budget:
            closed+=1
            continue
        singles=np.flatnonzero(cnt==1)
        choice=core[singles,ok[singles].argmax(axis=1)]
        alive=np.ones(len(choice),dtype=bool)
        conflicts=[]
        for i in range(len(choice)):
            if not alive[i]:continue
            alive[i]=False
            js=np.flatnonzero(alive & ~meet(choice[i],choice))
            if len(js):
                j=js[0]; alive[j]=False
                conflicts.append((int(rows[singles[i]]),int(rows[singles[j]])))
                if len(empty)+len(conflicts)>budget:break
        print("Vertex-disjoint forced-choice conflicts (C-row IDs):",conflicts)
        closed+=len(empty)+len(conflicts)>budget
    print("Assignments / pairwise compatible / certified impossible:",ncrit,compatible,closed)
    print("Verified packing saved in",w)
```
