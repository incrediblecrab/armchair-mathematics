```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
import networkx as nx

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std;
using M=unsigned;
using W=unsigned long long;
using G=array<M,24>;
M b(int i){return 1u<<i;}
W B(int i){return 1ull<<i;}
int pc(M m){return __builtin_popcount(m);}
int ix(M m){return __builtin_ctz(m);}
#define EACH(i,m) for(M _##i=(m);_##i;_##i&=_##i-1) for(int i=ix(_##i),once##i=1;once##i;once##i=0)
int s,d,n,cap,limit;
M C,U;
G S{};
int L[10],num[64],paircode[64][64];
vector<int> types;
vector<array<int,64>> aut;
W Ymask[8][8],escapeMask[8][8],touch[8];
long long multis=0,trapOK=0,nodes=0,hardLeaves=0,uniqueH=0,withType=0,withLayout=0;
map<int,long long> sing;
bool stopped=false;
chrono::steady_clock::time_point start;
bool timer(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>limit;}
void edge(G& H,int i,int j){H[i]|=b(j);H[j]|=b(i);}
G add(G H,int z,M m){EACH(i,m)H[i]|=b(z);H[z]=m;return H;}
bool path(const G&lo,const G&hi,int v,M av,int rem){
    M a=lo[v]&av;
    if(rem==1)return a;
    EACH(w,a)if(path(lo,hi,w,av&~(hi[v]|b(w)),rem-1))return true;
    return false;
}
bool p6(const G&lo,const G&hi,int z){
    for(int i=0;i<z;i++)if(path(lo,hi,i,(b(z)-1)^b(i),5))return true;
    return false;
}
M comp(const G&H,M a){
    M q=a&-a,C=q;
    while(q){int v=ix(q);q&=q-1;M h=H[v]&a&~C;C|=h;q|=h;}
    return C;
}
bool dismantle(const G&H,M C){
    while(pc(C)>1){
        M k=0;
        EACH(i,C){EACH(j,C^b(i))if(!((H[i]|b(i))&C&~(H[j]|b(j)))){k=b(i);break;}
            if(k)break;}
        if(!k)return false;
        C^=k;
    }
    return true;
}
int game(const G&lo,const G&hi,int z,int r){
    M R=b(r)-1,D[24],Q[24],S0[24][24],E[24][24],F[24][24],T[24][24];
    for(int i=0;i<z;i++){D[i]=lo[i]|b(i);Q[i]=hi[i]|b(i);}
    for(int i=0;i<z;i++)for(int j=0;j<z;j++)
        if(!(E[i][j]=S0[i][j]=R&~(D[i]|D[j])))return 1;
    for(int t=2;;t++){
        for(int i=0;i<z;i++)for(int j=i;j<z;j++){
            M a=0;EACH(v,E[i][j])a|=Q[v];F[i][j]=F[j][i]=a&R;
        }
        for(int i=0;i<z;i++)for(int j=0;j<z;j++){
            M a=R;EACH(v,D[i])a&=F[v][j];T[i][j]=a;
        }
        bool ch=false;
        for(int i=0;i<z;i++)for(int j=i;j<z;j++){
            M a=S0[i][j];EACH(v,D[j])a&=T[i][v];
            if(!a)return t;
            ch|=a!=E[i][j];E[i][j]=E[j][i]=a;
        }
        if(!ch)return 0;
    }
}
using Key=array<M,14>;
Key canon(const G&H,vector<M>P){
    for(;;){
        bool change=false;
        for(int si=0;si<(int)P.size()&&!change;si++){
            vector<M> Q;
            for(M a:P){
                if(!(a&(a-1))){Q.push_back(a);continue;}
                M by[16]={},used=0;
                EACH(i,a){int k=pc(H[i]&P[si]);by[k]|=b(i);used|=b(k);}
                EACH(k,used)Q.push_back(by[k]);
            }
            if(Q.size()>P.size()){P.swap(Q);change=true;}
        }
        if(!change)break;
    }
    Key best;best.fill(~0u);
    if((int)P.size()==n){
        best.fill(0);
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(H[ix(P[i])]&P[j])best[i]|=b(j);
        return best;
    }
    int k=-1;for(int i=0;i<(int)P.size();i++)if(pc(P[i])>1&&(k<0||pc(P[i])<pc(P[k])))k=i;
    M past=0;
    EACH(v,P[k]){
        bool tw=false;EACH(w,past)if(!((H[v]^H[w])&~(b(v)|b(w)))){tw=true;break;}
        if(tw)continue;
        past|=b(v);
        auto Q=P;Q[k]^=b(v);Q.insert(Q.begin()+k,b(v));
        best=min(best,canon(H,Q));
    }
    return best;
}
set<Key> seen;
bool anyLayout(const G&H,const vector<M>&good,int a,int left,G&J){
    if(!left){
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if(i!=j && !(J[i]&~(J[j]|b(j))))return false;
        G K=add(J,n+cap,((b(cap)-1)<<n));
        if(game(K,K,n+cap+1,n))return false;
        printf("PENDING R:");for(int i=0;i<n;i++)printf(" %x",H[i]);
        printf(" ; outer types:");for(int i=n;i<n+cap;i++)printf(" %x",J[i]);puts("");fflush(stdout);
        return true;
    }
    for(int h=a;h<(int)good.size();h++){
        bool ok=true;EACH(v,good[h])if(pc(J[v])>=cap){ok=false;break;}
        if(!ok)continue;
        G K=add(J,n+cap-left,good[h]);
        if(anyLayout(H,good,h,left-1,K))return true;
    }
    return false;
}
void outer(const G&H){
    ++hardLeaves;
    if(!seen.insert(canon(H,{b(n)-1})).second)return;
    ++uniqueH;
    M av=0;
    for(int i=0;i<n;i++)if(pc(H[i])<cap)av|=b(i);
    vector<M> good;
    for(M a=av;a;a=(a-1)&av){
        if(pc(a)>=cap)continue;
        G K=add(H,n,a);
        if(path(K,K,n,b(n)-1,4)||p6(K,K,n+1))continue;
        K=add(K,n+1,b(n));
        int t=game(K,K,n+2,n);
        ++sing[t];if(!t)good.push_back(a);
    }
    if(!good.empty()){
        ++withType;
        G J=H;
        if(anyLayout(H,good,0,cap,J))++withLayout;
    }
}
void complete(G lo,G hi){
    if(stopped)return;
    if((++nodes&255)==0&&timer()){stopped=true;return;}
    for(int i=s+1;i<n;i++){
        int deg=pc(lo[i]);if(deg>d)return;
        if(deg==d){
            EACH(j,hi[i]&~lo[i])hi[j]&=~b(i);
            hi[i]=lo[i];
        }
    }
    if(p6(lo,hi,n))return;
    if(game(lo,hi,n,n))return;
    int x=-1,y=-1,best=-1;
    for(int i=s+1;i<n;i++)EACH(j,hi[i]&~lo[i]){
        int score=pc(lo[i])+pc(lo[j]);
        if(score>best){best=score;x=i;y=j;}
    }
    if(x<0){outer(lo);return;}
    G K=hi;K[x]^=b(y);K[y]^=b(x);complete(lo,K);
    edge(lo,x,y);complete(lo,hi);
}
bool passTrap(W present,W doubled){
    EACH(v,C){
        M starts=C&~(S[v]|b(v));bool some=false;
        EACH(r,starts){
            if(starts==b(r)&&!(present&touch[r]))continue;
            bool ok=true;
            EACH(w,(S[v]|b(v))&C){
                W y=present&Ymask[w][r];
                if(!y)continue;
                W a=present&escapeMask[w][r];
                if(!a||(!(a&(a-1))&&(y&a)&&!(a&doubled))){ok=false;break;}
            }
            if(ok){some=true;break;}
        }
        if(!some)return false;
    }
    return true;
}
void layout(W present,W doubled,M cover){
    if((++multis&4095)==0&&timer()){stopped=true;return;}
    for(M a=U;a;){M c=comp(S,a);if(!(cover&c))return;a^=c;}
    if(!passTrap(present,doubled))return;
    ++trapOK;
    G lo=S,hi=S;
    for(int j=0;j<d;j++){
        M m=L[j]|b(s);
        lo=add(lo,s+1+j,m);hi=add(hi,s+1+j,m);
        for(int i=0;i<j;i++){
            int c=paircode[L[i]][L[j]];
            if(c==2)edge(lo,s+1+i,s+1+j);
            if(c&2)edge(hi,s+1+i,s+1+j);
        }
    }
    complete(lo,hi);
}
void grow(int k,int a,W present,W doubled,M cover,array<int,8>&loads){
    if(stopped)return;
    if(k==d){layout(present,doubled,cover);return;}
    for(int z=a;z<(int)types.size()&&!stopped;z++){
        int A=types[z];bool ok=true;
        EACH(i,(M)A)if(loads[i]==d){ok=false;break;}
        for(int j=0;j<k&&ok;j++)ok=paircode[A][L[j]]!=0;
        if(!ok)continue;
        L[k]=A;
        if(k<4||k==d-1){
            for(auto&perm:aut){
                int q[10];for(int j=0;j<=k;j++)q[j]=perm[L[j]];
                sort(q,q+k+1);
                if(lexicographical_compare(q,q+k+1,L,L+k+1)){ok=false;break;}
            }
        }
        if(!ok)continue;
        EACH(i,(M)A)loads[i]++;
        grow(k+1,z,present|B(A),doubled|(present&B(A)),cover|A,loads);
        EACH(i,(M)A)loads[i]--;
    }
}
int main(int argc,char**argv){
    s=atoi(argv[1]);d=atoi(argv[2]);n=s+1+d;cap=atoi(argv[3]);limit=atoi(argv[4]);U=b(s)-1;
    for(int i=0;i<s;i++)S[i]=atoi(argv[5+i]);
    for(M a=U;a;){M m=comp(S,a);if(!dismantle(S,m))C=m;a^=m;}
    if(!C)return 0;
    start=chrono::steady_clock::now();
    for(M a=0;a<=U;a++){
        G J=add(S,s+1,a|b(s));
        if(pc(a)<d&&!p6(J,J,s+2)){
            types.push_back(a);EACH(v,a)touch[v]|=B(a);
        }
    }
    for(int a:types)for(int c:types){
        G J=add(S,s+1,a|b(s));
        for(int e=0;e<=1;e++){
            G K=add(J,s+2,c|b(s)|(e?b(s+1):0));
            if(pc(K[s+1])<=d&&pc(K[s+2])<=d&&!p6(K,K,s+3))paircode[a][c]|=1<<e;
        }
    }
    for(int w=0;w<s;w++)for(int r=0;r<s;r++){
        M dw=S[w]|b(w),dr=S[r]|b(r);
        for(int a:types){
            if(!(dr&C&~(dw|a)))Ymask[w][r]|=B(a);
            if(!(a&b(r))||(a&b(w)))continue;
            bool esc=true;EACH(p,dw&C)if(!(a&C&~(S[p]|b(p)))){esc=false;break;}
            if(esc)escapeMask[w][r]|=B(a);
        }
    }
    vector<int> p;for(int i=0;i<s;i++)p.push_back(i);
    do{
        array<int,64> f{};for(M a=1;a<=U;a++)f[a]=f[a&(a-1)]|b(p[ix(a)]);
        bool ok=true;for(int i=0;i<s;i++)if((M)f[S[i]]!=S[p[i]])ok=false;
        if(ok)aut.push_back(f);
    }while(next_permutation(p.begin(),p.end()));
    array<int,8> loads{};for(int i=0;i<s;i++)loads[i]=pc(S[i]);
    grow(0,0,0,0,0,loads);
    printf("%s multisets=%lld pass_release_test=%lld completion_nodes=%lld resistant_leaves=%lld distinct_resistant_R=%lld R_with_resistant_outer_type=%lld R_with_pending_layout=%lld ; outer type turns:",
           stopped?"PARTIAL":"EXHAUSTED",multis,trapOK,nodes,hardLeaves,uniqueH,withType,withLayout);
    for(auto [t,c]:sing)printf(" %d:%lld",t,c);puts("");fflush(stdout);
}
'''
def hard(H):
    for comp in nx.connected_components(H):
        J=H.subgraph(comp).copy()
        while len(J)>1:
            D={i:set(J[i])|{i} for i in J}
            v=next((i for i in J if any(i!=j and D[i]<=D[j] for j in J)),None)
            if v is None:
                return True
            J.remove_node(v)
    return False

with TemporaryDirectory(prefix="guard22-") as tmp:
    p=Path(tmp)
    (p/"complete.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"complete.cpp"),"-o",str(p/"complete")],check=True)
    atlas=nx.graph_atlas_g()
    end=time.monotonic()+274
    for s,d,cap,budget in [(4,8,8,22),(5,7,8,68),(6,6,8,10)]:
        gs=[H for H in atlas if len(H)==s and hard(H)]
        gs.sort(key=lambda H:(nx.to_graph6_bytes(H,header=False).strip()!=b"Dhc",
                              nx.to_graph6_bytes(H,header=False).strip()!=b"EhEG",
                              len(H.edges)))
        for H in gs:
            sec=min(budget,int(end-time.monotonic())-3)
            if sec<=0:break
            masks=[sum(1<<j for j in H[i]) for i in range(s)]
            print("R-order/internal degree/outer cap/S-graph6:",s+1+d,d,cap,
                  nx.to_graph6_bytes(H,header=False).strip().decode(),flush=True)
            try:
                subprocess.run([str(p/"complete"),*map(str,[s,d,cap,sec,*masks])],
                               timeout=sec+3,check=True)
            except subprocess.TimeoutExpired:
                print("PARTIAL wall limit",flush=True)
        if time.monotonic()>=end-3:break
```
