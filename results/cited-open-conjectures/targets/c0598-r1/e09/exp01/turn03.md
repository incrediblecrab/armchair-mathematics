```python
from pathlib import Path
import tempfile, subprocess, shutil, hashlib

work = Path(tempfile.mkdtemp(prefix="p7-refutations-", dir=".")).resolve()
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using I=vector<int>; using W=uint64_t; using V=vector<W>;
int lo(int b){return __builtin_ctz((unsigned)b);}
int pc(int b){return __builtin_popcount((unsigned)b);}
int pack(const I&c){int s=0;for(int v:c)s=16*s+v;return s;}
I unpack(int s){I c(4);for(int i=3;i>=0;i--){c[i]=s%16;s/=16;}return c;}
I extend(I B,int a){int n=B.size();for(int i=0;i<n;i++)if(a&(1<<i))B[i]|=1<<n;B.push_back(a);return B;}
I seed(int m){
    I B(10);auto edge=[&](int i,int j){B[i]|=1<<j;B[j]|=1<<i;};
    for(int i=0;i<5;i++)edge(i,i+1);
    for(int i=0;i<4;i++){edge(i,6+i);edge(5,6+i);}
    int k=0;for(int i=6;i<10;i++)for(int j=i+1;j<10;j++,k++)if(m&(1<<k))edge(i,j);
    return B;
}
I root(int i){I c;for(int v=0;v<5;v++)if(v!=(i?i-1:4))c.push_back(v);return c;}

W forbidden1[32768]; uint32_t forbidden2[1024][32];
unsigned char proj[2048][2048];
int sig(const I&B,int s){
    int k=0,x=0;
    for(int i=s;i;i&=i-1)for(int j=i&(i-1);j;j&=j-1,k++)x|=((B[lo(i)]>>lo(j))&1)<<k;
    return x;
}
void setup(){
    I p={0,1,2,3,4,5,6};
    do{
        if(p.front()>p.back())continue;
        I B(7);for(int i=1;i<7;i++){int x=p[i-1],y=p[i];B[x]|=1<<y;B[y]|=1<<x;}
        forbidden1[sig(B,63)]|=W(1)<<(B[6]&63);
        if(B[5]&64)forbidden2[sig(B,31)][B[5]&31]|=uint32_t(1)<<(B[6]&31);
    }while(next_permutation(p.begin(),p.end()));
    for(int s=1;s<2048;s++)if(pc(s)<=6)for(int t=0;t<2048;t++)
        proj[s][t]=2*proj[s&(s-1)][t]+!!(t&(s&-s));
}
I singles(const I&B,const I&live){
    int N=1<<B.size();I t;
    for(int a=0;a<N;a++)if(live[a&1023])t.push_back(a);
    for(int s=0;s<N;s++)if(pc(s)==6){
        W bad=forbidden1[sig(B,s)];
        if(bad)t.erase(remove_if(t.begin(),t.end(),[&](int a){return (bad>>proj[s][a])&1;}),t.end());
    }
    return t;
}
struct Step{array<int,11> child{};int d=0;};
struct Rows{
    int n; vector<I> t[5]; I id[5]; vector<Step> layer[5];vector<I> dest;I B;
    int key(const I&c){int a=0;for(int v:c)a=n*a+v;return a;}
    Rows(const I&b):n(b.size()),B(b){
        t[0]={{}};
        for(int k=1;k<=4;k++)for(auto c:t[k-1])for(int j=c.empty()?0:c.back();j<n;j++){
            I v=c;v.push_back(j);t[k].push_back(v);
        }
        int pow=1;
        for(int k=0;k<=4;k++,pow*=n){
            id[k].resize(pow);
            for(int i=0;i<(int)t[k].size();i++){I c=t[k][i];do{id[k][key(c)]=i;}while(next_permutation(c.begin(),c.end()));}
        }
        for(int j=1;j<=4;j++)for(const I&r:t[j])for(const I&m:t[4-j]){
            Step st;int mask=B[r[0]]|(1<<r[0]);I tail(r.begin()+1,r.end());
            int off=id[j-1][key(tail)]*t[5-j].size();
            for(int b=mask;b;b&=b-1){I v=m;v.push_back(lo(b));st.child[st.d++]=off+id[5-j][key(v)];}
            layer[j].push_back(st);
        }
        dest.resize(t[4].size());
    }
    const I& moves(int r){
        if(!dest[r].empty())return dest[r];
        I seen(dest.size());
        function<void(int,int)> rec=[&](int j,int code){
            if(j==4){seen[id[4][code]]=1;return;}
            int v=t[4][r][j];for(int b=B[v]|(1<<v);b;b&=b-1)rec(j+1,n*code+lo(b));
        };
        rec(0,0);for(int i=0;i<(int)seen.size();i++)if(seen[i])dest[r].push_back(i);
        return dest[r];
    }
};
struct Node{int c,q,d;};
struct Proof{int a=-1,rootid=-1;vector<Node> nodes;I dependencies;};
bool solve(const I&B,const I&live,Proof&proof){
    int n=B.size();I T=singles(B,live);int Q=n+T.size(),w=(Q+63)/64;
    V E(Q*w);
    auto edge=[&](int i,int j){E[i*w+j/64]|=W(1)<<(j%64);};
    for(int i=0;i<n;i++)E[i*w]=B[i];
    for(int j=0;j<(int)T.size();j++){
        int q=n+j;E[q*w]|=T[j];for(int b=T[j];b;b&=b-1)edge(lo(b),q);
        for(int v=n;v<Q;v++)edge(q,v);
    }
    V groups(32*w),ban(w);
    for(int s=0;s<(1<<n);s++)if(pc(s)==5){
        auto bad=forbidden2[sig(B,s)];
        if(none_of(bad,bad+32,[](uint32_t x){return x!=0;}))continue;
        fill(groups.begin(),groups.end(),0);array<I,32> by;
        for(int j=0;j<(int)T.size();j++){
            int x=proj[s][T[j]],q=n+j;groups[x*w+q/64]|=W(1)<<(q%64);by[x].push_back(q);
        }
        for(int x=0;x<32;x++)if(bad[x]&&!by[x].empty()){
            fill(ban.begin(),ban.end(),0);
            for(uint32_t b=bad[x];b;b&=b-1){int y=__builtin_ctz(b);for(int k=0;k<w;k++)ban[k]|=groups[y*w+k];}
            for(int q:by[x])for(int k=0;k<w;k++)E[q*w+k]&=~ban[k];
        }
    }
    // E is the distinct-edge relation; equality does not depend on E[q,q].
    Rows R(B);int h=R.t[4].size();vector<V> hist(1,V(h*w));V P(h*w),buf[2];
    for(int r=0;r<h;r++){
        int d=0,cover=0;for(int v:R.t[4][r]){d|=1<<v;cover|=B[v]|(1<<v);}
        hist[0][r*w]=((1<<n)-1)&~cover;
        for(int j=0;j<(int)T.size();j++)if(!(T[j]&d)){int q=n+j;hist[0][r*w+q/64]|=W(1)<<(q%64);}
    }
    auto bit=[&](const V&s,int r,int q){return (s[r*w+q/64]>>(q%64))&1;};
    for(;;){
        const V&S=hist.back();
        for(int i=0;i<5;i++)if(!bit(S,R.id[4][R.key(root(i))],5+i)){proof.rootid=i;break;}
        if(proof.rootid>=0)break;
        P=S;
        for(int r=0;r<h;r++)for(int k=0;k<w;k++)for(W b=S[r*w+k];b;b&=b-1){
            int q=64*k+__builtin_ctzll(b);for(int l=0;l<w;l++)P[r*w+l]|=E[q*w+l];
        }
        const W* in=P.data();
        for(int j=1;j<=4;j++){
            auto&out=buf[j%2];auto&steps=R.layer[j];out.resize(steps.size()*w);
            for(int i=0;i<(int)steps.size();i++){
                auto&st=steps[i];W*v=out.data()+i*w;copy_n(in+w*st.child[0],w,v);
                for(int k=1;k<st.d;k++)for(int l=0;l<w;l++)v[l]&=in[w*st.child[k]+l];
            }
            in=out.data();
        }
        V next=S;for(int i=0;i<h*w;i++)next[i]&=in[i];if(next==S)return false;
        hist.push_back(move(next));
    }
    unordered_set<int> done;
    function<void(int,int)> extract=[&](int r,int q){
        if(done.count(r*Q+q))return;
        int rank=0;while(bit(hist.at(rank),r,q))rank++;assert(rank>0);
        V reply(E.begin()+q*w,E.begin()+(q+1)*w);reply[q/64]|=W(1)<<(q%64);
        int best=-1,cost=Q+1;
        for(int d:R.moves(r)){
            bool blocks=true;int size=0;
            for(int k=0;k<w;k++){
                if(reply[k]&hist[rank-1][d*w+k]){blocks=false;break;}
                size+=__builtin_popcountll(reply[k]&hist[0][d*w+k]);
            }
            if(blocks&&size<cost){best=d;cost=size;if(!cost)break;}
        }
        assert(best>=0);
        for(int k=0;k<w;k++)for(W b=reply[k]&hist[0][best*w+k];b;b&=b-1)
            extract(best,64*k+__builtin_ctzll(b));
        done.insert(r*Q+q);
        proof.nodes.push_back({pack(R.t[4][r]),q<n?q:16+T[q-n],pack(R.t[4][best])});
    };
    int i=proof.rootid;extract(R.id[4][R.key(root(i))],5+i);return true;
}

// The checker below uses neither the path-pattern tables nor the game tables.
// It enumerates actual chordless paths, matches four individual cop moves,
// and verifies a bottom-up proof DAG against ALL possible named/unnamed replies.
bool pathdfs(const I&B,int v,int avail,int length){
    if(length==7)return true;
    for(int b=B[v]&avail;b;b&=b-1){int w=lo(b);if(pathdfs(B,w,avail&~B[v]&~(1<<w),length+1))return true;}
    return false;
}
bool p7(const I&B){
    int all=(1<<B.size())-1;for(int v=0;v<(int)B.size();v++)if(pathdfs(B,v,all^(1<<v),1))return true;
    return false;
}
void check(const I&H,Proof&p,const I&order,int idx){
    I B=p.a<0?H:extend(H,p.a);int n=B.size(),N=1<<n;assert(!p7(B));
    I single(N,-1),blocked(1024);
    auto valid=[&](int t){if(single[t]<0)single[t]=!p7(extend(B,t));return single[t]!=0;};
    map<pair<int,int>,bool> pairs;
    auto adj=[&](int t,int v){
        auto k=make_pair(min(t,v),max(t,v));auto it=pairs.find(k);
        if(it!=pairs.end())return it->second;
        return pairs[k]=!p7(extend(extend(B,t),v|(1<<n)));
    };
    unordered_set<uint64_t> proved;
    auto key=[](int c,int q){return uint64_t(c)*4096+q;};
    auto safe=[&](int d,int q){return !(d&(q>=16?q-16:B[q]|(1<<q)));};
    for(auto N0:p.nodes){
        I c=unpack(N0.c),d=unpack(N0.d);int q=N0.q;
        assert(is_sorted(c.begin(),c.end())&&is_sorted(d.begin(),d.end()));
        assert(c.back()<n&&d.back()<n&&((q>=0&&q<n)||(q>=16&&q<16+N&&valid(q-16))));
        int cm=0,dm=0;for(int i=0;i<4;i++){cm|=1<<c[i];dm|=1<<d[i];}
        assert(safe(cm,q));bool legal=false;
        do{
            bool z=true;for(int i=0;i<4;i++)z&=(c[i]==d[i]||((B[c[i]]>>d[i])&1));
            if(z){legal=true;break;}
        }while(next_permutation(d.begin(),d.end()));
        assert(legal);
        // Named replies: equality of named vertices is an actual pass.
        for(int y=0;y<n;y++)if(safe(dm,y)){
            bool step=(q==y)||(q<16?bool(B[q]&(1<<y)):bool((q-16)&(1<<y)));
            if(step)assert(proved.count(key(N0.d,y)));
        }
        // A missing successor must be a previously excluded seed type.
        // Equal full masks permit equality regardless of distinct-edge validity.
        for(int t=0;t<N;t++)if(!(t&dm)&&!blocked[t&1023]){
            if(q<16&&!(t&(1<<q)))continue;
            if(proved.count(key(N0.d,16+t)))continue;
            if(!valid(t))continue;
            bool pass=(q==16+t);
            bool distinct=(q<16)||adj(q-16,t);
            if(!pass&&!distinct)continue;
            assert(order[t&1023]>=0&&order[t&1023]<idx);
            blocked[t&1023]=1;
        }
        assert(proved.insert(key(N0.c,q)).second);
    }
    assert(proved.count(key(pack(root(p.rootid)),5+p.rootid)));
    for(int t=0;t<1024;t++)if(blocked[t])p.dependencies.push_back(t);
}
void run(int m){
    I H=seed(m),live(1024,1),order(1024,-1);assert(!p7(H));
    I T=singles(H,live);fill(live.begin(),live.end(),0);for(int a:T)live[a]=1;
    for(int a=0;a<1024;a++)assert(bool(live[a])==!p7(extend(H,a)));
    vector<Proof> proofs;int sweeps=0;
    auto base=[&](){Proof p;if(!solve(H,live,p))return false;proofs.push_back(move(p));return true;};
    bool loss=base();
    while(!loss){
        sweeps++;int kills=0;
        for(int a:T)if(live[a]){
            Proof p;p.a=a;
            if(solve(extend(H,a),live,p)){
                order[a]=proofs.size();proofs.push_back(move(p));live[a]=0;kills++;
                if(kills%32==0&&(loss=base()))break;
            }
        }
        if(!loss)loss=base();
        if(!loss&&!kills){
            printf("mask=%d surviving maximal domain:",m);for(int a:T)if(live[a])printf(" %d",a);
            printf(" (abstract audit gap)\n");return;
        }
    }
    // Slice away unused anchor exclusions. Only reached game proofs become axioms of the CNF.
    int n=proofs.size();I need(n);need[n-1]=1;int nodes=0,maxnodes=0,roots[5]={};
    for(int i=n-1;i>=0;i--)if(need[i]){
        auto&p=proofs[i];check(H,p,order,i);for(int a:p.dependencies)need[order[a]]=1;
        nodes+=p.nodes.size();maxnodes=max(maxnodes,(int)p.nodes.size());roots[p.rootid]++;
    }
    char name[64];sprintf(name,"mask%d.trace",m);FILE*tr=fopen(name,"w");assert(tr);
    sprintf(name,"mask%d.cnf",m);FILE*f=fopen(name,"w");assert(f);
    int h=count(need.begin(),need.end(),1);fprintf(f,"p cnf 1024 %d\n",h);
    for(int i=0;i<n;i++)if(need[i]){
        auto&p=proofs[i];if(p.a>=0)fprintf(f,"%d ",-1-p.a);
        for(int a:p.dependencies)fprintf(f,"%d ",1+a);fprintf(f,"0\n");
        fprintf(tr,"g %d %d %zu\n",p.a,p.rootid,p.nodes.size());
        for(auto v:p.nodes)fprintf(tr,"%d %d %d\n",v.c,v.q,v.d);
    }
    fclose(tr);fclose(f);
    printf("mask=%d types=%zu sweeps=%d exclusions-before-base=%d base-root=%d checked-core-clauses=%d DAG-nodes=%d largest-DAG=%d root-histogram=",
           m,T.size(),sweeps,n-1,proofs.back().rootid,h,nodes,maxnodes);
    for(int x:roots)printf(" %d",x);printf("\n");
}
int main(){setbuf(stdout,nullptr);setup();for(int m:{31,55,62,63})run(m);}
'''
(work/"replay.cpp").write_text(source)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc, "-O3", "-std=c++17", "replay.cpp", "-o", "replay"], cwd=work, check=True)
print("artifacts", work.name, flush=True)
subprocess.run([str(work/"replay")], cwd=work, check=True, timeout=265)

from pysat.solvers import Glucose4
for m in (31,55,62,63):
    f = work/f"mask{m}.cnf"
    if not f.exists():
        continue
    lines = f.read_text().splitlines()
    cnf = [list(map(int,l.split()))[:-1] for l in lines[1:]]
    assert len(cnf) == int(lines[0].split()[-1])
    # Explicit RUP proof consisting just of the empty clause: check conflict by
    # unit propagation alone, with no SAT solver used by this proof checker.
    assignment = {}
    conflict = False
    for c in cnf:
        assert not any(assignment.get(abs(x)) == (x>0) for x in c)
        unassigned = [x for x in c if abs(x) not in assignment]
        if not unassigned:
            conflict = True
            break
        assert len(unassigned)==1 and unassigned[0]<0
        assignment[-unassigned[0]] = False
    assert conflict
    (work/f"mask{m}.drup").write_text("0\n")
    with Glucose4(bootstrap_with=cnf) as s:
        assert not s.solve()
    print("verified UNSAT",m,"propagated false",len(assignment),
          "base demands", [x-1 for x in cnf[-1]],
          "CNF sha256",hashlib.sha256(f.read_bytes()).hexdigest(),
          "DAG sha256",hashlib.sha256((work/f"mask{m}.trace").read_bytes()).hexdigest(),flush=True)
```
