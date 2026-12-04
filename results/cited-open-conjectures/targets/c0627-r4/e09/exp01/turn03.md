```python
from pathlib import Path
import tempfile, subprocess, shutil

work = Path(tempfile.mkdtemp(prefix="egz_pair_census_"))
old = Path("/tmp/egz13_xf0ktlw0/caps.txt")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <vector>
using namespace std;
using B=unsigned __int128;
using U=uint64_t;
using V=vector<int>;
using Clock=chrono::steady_clock;
const B ALL=(B(1)<<81)-1;
int A[81][81],N[81],D[81][4],P[]={1,3,9,27},planes[81][40];
B digit[4][3];
void init(){
    for(int a=0;a<81;a++)for(int i=0;i<4;i++){
        D[a][i]=a/P[i]%3;digit[i][D[a][i]]|=B(1)<<a;
    }
    for(int a=0;a<81;a++)for(int b=0;b<81;b++)
        for(int i=0;i<4;i++)A[a][b]+=P[i]*((D[a][i]+D[b][i])%3);
    int h=0;
    for(int a=0;a<81;a++)N[a]=A[a][a];
    for(int u=1;u<81;u++)if(u<N[u]){
        for(int a=0;a<81;a++){
            int s=0;for(int i=0;i<4;i++)s+=D[a][i]*D[u][i];
            planes[a][h]=3*h+s%3;
        }
        h++;
    }
}
U mix(U x){
    x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
struct Cap{
    V c; array<bool,81> in{};array<U,13> v{};
    int e[13][13]{};U key=0;
    Cap(V s):c(s){
        int pc[120]{},dir[81]{},mid[81]{};
        for(int x:c){in[x]=true;for(int p:planes[x])pc[p]++;}
        for(int x:c)for(int y:c)if(x<y){
            int d=A[x][N[y]];dir[min(d,N[d])]++;mid[A[x][y]]++;
        }
        for(int i=0;i<(int)c.size();i++){
            int x=c[i];for(int p:planes[x])v[i]+=mix(pc[p]);
            for(int j=0;j<(int)c.size();j++)if(i!=j){
                int y=c[j],d=A[x][N[y]];
                e[i][j]=16*dir[min(d,N[d])]+mid[A[x][y]];
                v[i]+=mix(200+e[i][j]);
            }
            key+=mix(v[i]);
        }
    }
};
bool iso(const Cap&s,const Cap&t,int dep,int used,int*f){
    if(dep==5){
        int g[4][3]{};for(int i=0;i<4;i++){
            g[i][1]=A[t.c[f[i+1]]][N[t.c[f[0]]]];g[i][2]=N[g[i][1]];
        }
        bool seen[81]{};
        for(int x:s.c){
            int y=t.c[f[0]];for(int i=0;i<4;i++)y=A[y][g[i][D[x][i]]];
            if(!t.in[y]||seen[y])return false;seen[y]=true;
        }
        return true;
    }
    for(int i=0;i<(int)t.c.size();i++)if(!(used>>i&1)&&s.v[dep]==t.v[i]){
        bool ok=true;for(int j=0;j<dep;j++)if(s.e[dep][j]!=t.e[i][f[j]])ok=false;
        if(ok){f[dep]=i;if(iso(s,t,dep+1,used|(1<<i),f))return true;}
    }
    return false;
}
vector<V> caps[14];
void catalog(const char*filename){
    ifstream in(filename);
    if(in){
        string line;while(getline(in,line)){
            istringstream ss(line);V c;int x;while(ss>>x)c.push_back(x);
            if(!c.empty())caps[c.size()].push_back(c);
        }
    }else{
        vector<Cap> cur{Cap({0,1,3,9,27})};
        for(int h=5;h<=13;h++){
            vector<Cap> next;unordered_map<U,V> buckets;
            for(const Cap&s:cur){
                caps[h].push_back(s.c);if(h==13)continue;
                auto bad=s.in;
                for(int x:s.c)for(int y:s.c)if(x<y)bad[N[A[x][y]]]=true;
                for(int x=0;x<81;x++)if(!bad[x]){
                    V c=s.c;c.push_back(x);Cap t(c);bool old=false;int f[5];
                    V&bucket=buckets[t.key];
                    for(int i:bucket)if(iso(t,next[i],0,0,f)){old=true;break;}
                    if(!old){bucket.push_back(next.size());next.push_back(t);}
                }
            }
            cur.swap(next);
        }
    }
    int expected[]={1,4,9,30,90,267,670,1437,2225};
    ofstream out("caps.txt");
    for(int h=5;h<=13;h++){
        assert((int)caps[h].size()==expected[h-5]);
        for(auto&c:caps[h]){for(int a:c)out<<a<<' ';out<<'\n';}
    }
}
inline B shift(B b,int a){
    for(int i=0;i<4;i++){
        int p=P[i];
        if(D[a][i]==1)b=((b&~digit[i][2])<<p)|((b&digit[i][2])>>(2*p));
        if(D[a][i]==2)b=((b&~digit[i][0])>>p)|((b&digit[i][0])<<(2*p));
    }
    return b;
}
B reflect(B b){
    for(int i=0;i<4;i++)b=(b&digit[i][0])|((b&digit[i][1])<<P[i])|((b&digit[i][2])>>P[i]);
    return b;
}
using Layers=array<B,16>;
void insert(Layers&d,int n,int a){
    for(int i=n+1;i>0;i--)if(d[i]!=ALL)d[i]|=shift(d[i-1],a);
}
Layers base(const V&c){
    Layers d{};d[0]=1;int n=0;for(int a:c)insert(d,n++,a);return d;
}
Layers weighted(const Layers&start,const V&c,int dm){
    Layers d=start;int n=c.size();
    for(int i=0;i<(int)c.size();i++)if(dm>>i&1)insert(d,n++,c[i]);
    return d;
}
struct Gaps{
    B h[9],nh[9];
    Gaps(const Layers&d){
        for(int j=0;j<=8;j++){
            h[j]=ALL^(d[12-j]|(j<=3?d[3-j]:B(0)));nh[j]=reflect(h[j]);
        }
    }
    bool ok(int j,int k,int v)const{
        return !h[j]||!h[k]||!(h[j]&shift(nh[k],N[v]));
    }
};
int pc(int m){return __builtin_popcount((unsigned)m);}
struct Rel{int mask,j,k,v;};
void relations(const V&c,int i,int mask,int len,int sum,int v,vector<Rel>&out){
    if(i==(int)c.size()){
        if(!mask)return;
        int target=N[sum];
        for(int t=0;t<4;t++)if(int z=D[target][t]){
            len+=z;mask|=1<<(t+1);v=A[v][P[t]];
        }
        int z=(3-len%3)%3;if(z){len+=z;mask|=1;}
        int j=len/3;out.push_back({mask,j,pc(mask)-j,v});return;
    }
    relations(c,i+1,mask,len,sum,v,out);
    int x=c[i],m=mask|(1<<i),s=A[sum][x],w=A[v][x];
    relations(c,i+1,m,len+1,s,w,out);
    if(mask)relations(c,i+1,m,len+2,A[s][x],w,out);
}
struct Stats{
    long long roots=0,miss=0,nodes[8]{},cuts[8]{};
};
Clock::time_point started;
bool timed=false;
long long visits=0;
ofstream survivor;
struct Extend{
    const V&c;int W,dm,lost,end;
    V pts;Stats &st;
    bool ok[9][9][81]{};
    Extend(const V&cap,int w,int d,int l,const Gaps&g,Stats&s):
      c(cap),W(w),dm(d),lost(l),end(w==14?13:10),st(s){
        for(int i=0;i<(int)c.size();i++)if(!(lost>>i&1))pts.push_back(c[i]);
        for(int j=1;j<=8;j++)for(int k=1;k<=8;k++)for(int v=0;v<81;v++)ok[j][k][v]=g.ok(j,k,v);
    }
    // Orient every new relation so that the added carrier has coefficient 1.
    // The old coefficients then force its residue to be -sum.
    void decide(int idx,int len,int size,int sum,int v,bool*un,int&left){
        if(!left)return;
        int a=pts[idx],z0=0,z1=2;
        if(idx+1==(int)pts.size())z0=z1=(2-len%3);
        for(int z=z0;z<=z1&&left;z++){
            int s=z?A[sum][z==1?a:N[a]]:sum;
            int w=z?A[v][a]:v;
            if(idx+1!=(int)pts.size()){
                decide(idx+1,len+z,size+(z!=0),s,w,un,left);
            }else{
                int x=N[s];if(!un[x])continue;
                int j=(len+z+1)/3,k=size+(z!=0)+1-j;
                if(ok[j][k][A[w][x]]){un[x]=false;--left;}
            }
        }
    }
    void run(int lo,int depth){
        if((++visits&255)==1&&chrono::duration<double>(Clock::now()-started).count()>240)timed=true;
        if(timed)return;
        st.nodes[depth]++;
        if((int)pts.size()==end){
            st.miss++;survivor<<W<<' '<<dm<<' '<<lost<<" cap";
            for(int a:c)survivor<<' '<<a;survivor<<" eligible";
            for(int a:pts)survivor<<' '<<a;survivor<<'\n';
            if(st.miss==1){
                cout<<"FIRST FULL MISS W="<<W<<" dm="<<dm<<" lost="<<lost<<" cap:";
                for(int a:c)cout<<' '<<a;cout<<" eligible:";for(int a:pts)cout<<' '<<a;cout<<endl;
            }
            return;
        }
        bool un[81]{};fill(un+lo,un+81,true);int left=81-lo;
        decide(0,0,0,0,0,un,left);
        st.cuts[depth+1]+=81-lo-left;
        for(int a=lo;a<81&&!timed;a++)if(un[a]){
            pts.push_back(a);run(a,depth+1);pts.pop_back();
        }
    }
};
int main(int argc,char**argv){
    started=Clock::now();init();catalog(argv[1]);
    for(int a=0;a<81;a++)for(int b=0;b<81;b++)assert(shift(B(1)<<b,a)==(B(1)<<A[a][b]));
    ofstream pending("pending.txt");
    for(int W:{14,15})for(int h=(W+1)/2;h<=13;h++){
        long long profiles=0,miss12=0,tested=0,roots=0,failed=0;
        V losses;
        for(int m=0;m<(1<<h);m++)
            if(W==14?m==0:(pc(m)<=3&&h-pc(m)<=10))losses.push_back(m);
        for(int ci=0;ci<(int)caps[h].size();ci++){
            const V&c=caps[h][ci];assert(c[0]==0&&c[1]==1&&c[2]==3&&c[3]==9&&c[4]==27);
            vector<Rel> rel;relations(c,5,0,0,0,0,rel);
            auto initd=base(c);
            for(int dm=0;dm<(1<<h);dm++)if(pc(dm)==W-h){
                profiles++;auto d=weighted(initd,c,dm);
                if(d[12]&1)continue;miss12++;
                if(W==15&&d[10]==ALL)continue;tested++;
                Gaps g(d);
                for(int lost:losses){
                    roots++;bool pass=false;
                    for(auto r:rel)if(!(lost&r.mask)&&g.ok(r.j,r.k,r.v)){pass=true;break;}
                    if(!pass){failed++;pending<<W<<' '<<h<<' '<<ci<<' '<<dm<<' '<<lost<<'\n';}
                }
            }
        }
        cout<<"ACTIVE W,h,profiles,12miss,afterFilter,lossPatterns,needExtension: "
            <<W<<' '<<h<<' '<<profiles<<' '<<miss12<<' '<<tested<<' '<<roots<<' '<<failed<<endl;
    }
    pending.close();ifstream in("pending.txt");survivor.open("survivors.txt");
    int w,h,ci,dm,lost,lastW=0,lastH=0;Stats st;
    auto summary=[&](){
        if(!lastW)return;
        cout<<"EXT W,h="<<lastW<<','<<lastH<<" roots="<<st.roots
            <<" full-misses="<<st.miss<<" uncertified-prefixes-by-depth:";
        for(auto n:st.nodes)cout<<' '<<n;
        cout<<" certified-children-by-depth:";for(auto n:st.cuts)cout<<' '<<n;
        cout<<(timed?" PARTIAL":" complete")<<endl;
    };
    while(in>>w>>h>>ci>>dm>>lost){
        if(w!=lastW||h!=lastH){summary();st=Stats{};lastW=w;lastH=h;}
        const V&c=caps[h][ci];Gaps g(weighted(base(c),c,dm));
        Extend ex(c,w,dm,lost,g,st);st.roots++;ex.run(0,0);
        if(timed)break;
    }
    summary();cout<<"extension census "<<(timed?"TIME LIMIT":"COMPLETE")<<endl;
}
'''
(work/"search.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc, "-O3", "-std=c++17", "search.cpp", "-o", "search"], cwd=work, check=True)
print("census directory:", work, flush=True)
subprocess.run([str(work/"search"), str(old)], cwd=work, timeout=278, check=True)
```
