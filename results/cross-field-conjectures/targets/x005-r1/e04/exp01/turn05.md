```python
import hashlib, shutil, subprocess, tempfile, time
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <map>
#include <set>
#include <vector>
using namespace std;
using L=vector<int>;
using P=array<int,2>;
const int TERM=32767;
int o[8],K[8],past[9],future_[9],D[9],sub[16],live_[16],has_[16],im[16][32768];
int op[8],first_[9],colored[8],start;
long long N,ordinary,dom,rest,bothTried,dfsCalls,stats[2][6]={};
FILE *archive;
map<L,L> cache_;
struct Node{int s,c,F,W,domain; P x;};
vector<Node> v;
int B(int h){return 1<<h;}
L norm(L a){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());return a;}
const L& lattice(L g){
    g=norm(g);auto it=cache_.find(g);if(it!=cache_.end())return it->second;
    L a=g;set<int> seen(a.begin(),a.end());
    for(size_t i=0;i<a.size();i++)for(size_t j=0;j<i;j++)
        for(int z:{a[i]|a[j],a[i]&a[j]})if(seen.insert(z).second)a.push_back(z);
    return cache_.emplace(g,norm(a)).first->second;
}
void identify(){for(int a:o)printf("%d",a+1);printf(" key=");for(int k:K)printf("%04x,",k);}
void fail(const char*msg,int t,int b,int h,int u){
    printf("FIRST DISCREPANCY %s word=",msg);identify();
    printf(" t=%d b=%d h=%d u=%d\n",t,b,h,u);fflush(stdout);exit(1);
}
int pre(int W,int c,int d){int z=W&has_[c];return (z|(z>>c))&d;}
int post(int i){int c=1<<o[i];return im[c][K[i]];}
int witness(int i,int W,int H){
    // If an exit rejects any member of H, the witness must reject that
    // exit too. All nonempty lattice formulas preserve this implication.
    int candidates=W;
    for(int j=i;j<8 && candidates;j++)if(H&~K[j])candidates&=~K[j];
    return candidates?__builtin_ctz(candidates):-1;
}
bool assign(int t,int i,P R){
    Node& n=v[t];
    for(int b=0;b<2;b++){
        int H=R[b]&n.W&live_[n.F];
        n.x[b]=H?witness(i,n.W,H):-1;
        if(H && n.x[b]<0)return false;
    }
    return true;
}
bool search(int i,P R){
    dfsCalls++;
    for(int t=first_[i];t<(i==8?(int)v.size():colored[i]);t++)
        if(!assign(t,i,R))return false;
    if(i==8)return true;
    int c=1<<o[i],l=live_[future_[i+1]];
    P add={im[c][R[0]&K[i]]&l,im[c][R[1]&K[i]]&l};
    P tested[4];int nt=0;
    for(int f:{2,3,0,1}){  // output at input b is bit b of f
        P hit={0,0};for(int b=0;b<2;b++)hit[(f>>b)&1]|=add[b];
        if(find(tested,tested+nt,hit)!=tested+nt)continue;
        tested[nt++]=hit;
        if(!assign(colored[i],i+1,hit))continue;
        P next={(R[0]|hit[0])&l,(R[1]|hit[1])&l};
        op[i]=f;
        if(search(i+1,next))return true;
    }
    return false;
}
bool maxima(int t,int R){
    Node& n=v[t];int H=R&n.W&live_[n.F],count=0;
    n.x={-1,-1};
    for(int h=0;h<15;h++)if(H&B(h)){
        bool maximal=true;
        for(int k=h+1;k<15;k++)if((H&B(k))&&(k&h)==h){maximal=false;break;}
        if(maximal){if(count==2)return false;n.x[count++]=h;}
    }
    return true;
}
bool dominating(){
    int R=1;
    for(int i=0;i<=8;i++){
        for(int t=first_[i];t<(i==8?(int)v.size():colored[i]);t++)if(!maxima(t,R))return false;
        if(i<8){
            int hit=im[1<<o[i]][R&K[i]];
            if(!maxima(colored[i],hit))return false;
            R|=hit;
        }
    }
    return true;
}
bool later(const Node&a,const Node&d){return d.s>a.s || (d.s==a.s && !a.c);}
int entryRaw(const Node&d){return d.c?K[d.s/2]:d.W;}
void word16(int x){fputc(x&255,archive);fputc(x>>8,archive);}
void certify(int kind){
    int n=v.size();
    vector<signed char> delta(2*n*n,-1);
    for(int t=0;t<n;t++)for(int b=0;b<2;b++){
        const Node&a=v[t];int x=a.x[b];if(x<0)continue;
        if(!(a.W&B(x))||!(a.domain&B(x)))fail("illegal witness",t,b,x,-1);
        for(int u=0;u<n;u++){
            const Node&d=v[u];if(!later(a,d))continue;
            int y=x|d.c;
            if(!(d.W&B(y)))continue;
            int q=b;
            if(!kind && d.c)q=(op[d.s/2]>>b)&1;
            if(kind){
                q=0;
                if((y|d.F)==15){
                    if(d.x[0]<0 || (d.x[0]&y)!=y)q=1;
                    if(d.x[q]<0 || (d.x[q]&y)!=y)fail("no dominating output",t,b,x,u);
                }
            }
            delta[(2*t+b)*n+u]=q;
        }
    }
    // The following fixed-point checker only reads the frozen table.
    // It uses raw entry keys, not shifted/post-set membership, for coverage.
    vector<P> seen(n,{0,0});
    deque<array<int,3>> todo;seen[start][0]=1;todo.push_back({start,0,0});
    while(!todo.empty()){
        auto [t,b,h]=todo.front();todo.pop_front();stats[kind][0]++;
        const Node&a=v[t];int x=a.x[b];
        if(h==15||x<0||!(a.W&B(h))||!(a.W&B(x)))fail("live source",t,b,h,-1);
        if(kind && (x&h)!=h)fail("domination at source",t,b,h,-1);
        int unionRejectedAdam=0;
        for(int u=0;u<n;u++){
            const Node&d=v[u];
            if(d.s<a.s || (d.s==a.s && d.c))continue;
            int e=entryRaw(d)&a.domain;
            int q=delta[(2*t+b)*n+u];
            if(bool(e&B(x))!=(q>=0))fail("eligible successor mismatch",t,b,h,u);
            if(q<0){
                if((a.W&~e)==0)fail("possible Eve successor omitted",t,b,h,u);
                if((e&~a.W)==0)unionRejectedAdam|=e;
                continue;
            }
            stats[kind][1]++;stats[kind][2]+=(a.s==d.s);
            int k=h|d.c;
            if(k==15 || !(d.W&B(k)))fail("full or losing successor",t,b,h,u);
            if((k|d.F)!=15){stats[kind][3]++;continue;}
            if(kind && (d.x[q]<0 || (d.x[q]&(x|d.c))!=(x|d.c)))
                fail("dominating update on replay",t,b,h,u);
            if(!(seen[u][q]&B(k))){seen[u][q]|=B(k);todo.push_back({u,q,k});}
        }
        if((a.W&~unionRejectedAdam)==0)fail("possible Adam deadlock",t,b,h,-1);
    }
    for(P z:seen)for(int H:z)stats[kind][4]+=bool(H&(H-1));
    // Compact retained representation: updates reconstructed by the
    // deterministic rule above; witness 0 nibble means no live history.
    fputc(kind,archive);for(int a:o)fputc(a,archive);for(int k:K)word16(k);
    if(!kind){int f=0;for(int j=0;j<8;j++)f|=op[j]<<(2*j);word16(f);}
    word16(n);for(auto&a:v)fputc((a.x[0]+1)*16+(a.x[1]+1),archive);
}
void profile(const array<const L*,9>&G){
    N++;v.clear();start=-1;
    for(int i=0;i<=8;i++){
        first_[i]=v.size();
        for(int W:*G[i]){
            if(i==0 && (W&1))start=v.size();
            v.push_back({2*i,0,future_[i],W,D[i],{-1,-1}});
        }
        if(i<8){
            int c=1<<o[i];colored[i]=v.size();
            v.push_back({2*i+1,c,future_[i+1],post(i),D[i+1]&has_[c],{-1,-1}});
        }
    }
    assert(start>=0);
    if(search(0,{1,0})){ordinary++;certify(0);return;}
    bothTried++;
    if(dominating()){dom++;certify(1);return;}
    if(rest++==0){printf("first profile outside both sufficient rules: word=");identify();puts("");}
}
void rec(int i,L gens,array<const L*,9>&G){
    auto &S=lattice(gens);G[i]=&S;if(!i){profile(G);return;}
    int d=D[i-1],c=1<<o[i-1];L T;for(int W:S)T.push_back(pre(W,c,d));
    for(int &g:gens)g&=d;
    gens=norm(gens);gens.push_back(0);
    for(int k:norm(T)){K[i-1]=k;gens.back()=k;rec(i-1,gens,G);}
}
void orders(int i,int n,int*cnt){
    if(i==8){
        past[0]=future_[8]=0;
        for(int j=0;j<8;j++){past[j+1]=past[j]|(1<<o[j]);future_[7-j]=future_[8-j]|(1<<o[7-j]);}
        for(int j=0;j<=8;j++)D[j]=sub[past[j]];
        array<const L*,9> G;rec(8,{TERM},G);return;
    }
    for(int a=0;a<min(4,n+1);a++)if(cnt[a]<2){
        o[i]=a;cnt[a]++;orders(i+1,max(n,a+1),cnt);cnt[a]--;
    }
}
int main(int argc,char**argv){
    archive=fopen(argv[1],"wb");assert(archive);
    for(int p=0;p<16;p++)for(int h=0;h<16;h++){
        if((p&h)==h)sub[p]|=B(h);
        if((p&h)==p)has_[p]|=B(h);
        if((p|h)==15 && h!=15)live_[p]|=B(h);
    }
    for(int c:{1,2,4,8})for(int H=1;H<=TERM;H++)
        im[c][H]=im[c][H&(H-1)]|B(__builtin_ctz(H)|c);
    int cnt[4]={};orders(0,0,cnt);fclose(archive);
    printf("profiles=%lld ordinary=%lld dominating_after_ordinary=%lld remaining=%lld DFS_nodes=%lld\n",
           N,ordinary,dom,rest,dfsCalls);
    for(int k=0;k<2;k++)printf("class=%d live_triples=%lld transitions=%lld same_gap=%lld retired=%lld multi_history_slots=%lld\n",
           k,stats[k][0],stats[k][1],stats[k][2],stats[k][3],stats[k][4]);
    assert(N==111869 && ordinary+dom+rest==N);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"audit.cc").write_text(src,encoding="ascii")
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O2",str(p/"audit.cc"),"-o",str(p/"audit")],check=True)
    t=time.monotonic()
    subprocess.run([str(p/"audit"),str(p/"cert.bin")],timeout=275,check=True)
    data=(p/"cert.bin").read_bytes()
    print("combined certificate bytes:",len(data),"sha256:",hashlib.sha256(data).hexdigest(),
          "seconds:",round(time.monotonic()-t,2))
```
