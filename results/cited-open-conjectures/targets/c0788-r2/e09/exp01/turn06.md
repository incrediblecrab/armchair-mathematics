```python
import base64, itertools, math, shutil, struct, subprocess, tempfile, time, zlib
from pathlib import Path

raw = zlib.decompress(base64.b85decode("c-mtKWMv3tFkoc>(jg2EtPGAIz5|#a%n$(Phk$59kT{TbfY1Q6s|IW"))
profiles = struct.unpack("<7Q", raw)
for m in profiles:
    c = [(m >> (4*y)) & 15 for y in range(15)]
    assert sum(c) == 29 and max(c) == 5
    dp = [[0]*15 for _ in range(16)]
    dp[0][0] = 1
    for y, n in enumerate(c):
        for _ in range(n):
            for k in range(15, 0, -1):
                for h, v in enumerate(dp[k-1]):
                    dp[k][(h+y)%15] += v
    v = dp[15]
    S = 24*v[0] - 4*sum(v[::3]) - 6*sum(v[::5]) + sum(v)
    assert sum(v) == math.comb(29,15) and S <= 0
    print("profile",format(m,"015x"),"S",S,flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using ll=long long;
constexpr int R=8;
int plus3[8][8],g5[6][6],g15[6][6],f5[6][6];
struct Shape {array<int,3> c;array<int,6> s;bool mixed;};
vector<Shape> shapes[6];
int pop(unsigned x){return __builtin_popcount(x);}
int rot(int v,int i,int d){return ((v<<i)|(v>>(d-i)))&((1<<d)-1);}
void setup(){
    for(int a=0;a<8;a++)for(int b=0;b<8;b++)
        for(int i=0;i<3;i++)if(a>>i&1)plus3[a][b]|=rot(b,i,3);
    for(int c=0;c<=5;c++)for(int k=0;k<=c;k++)g5[c][k]=g15[c][k]=f5[c][k]=99;
    for(int d:{5,15})for(int m=0;m<(1<<d);m++){
        int c=pop(m);if(c>5)continue;
        int s[6]={1},n=0;
        for(int x=0;x<d;x++)if(m>>x&1)
            for(int k=++n;k;k--)s[k]|=rot(s[k-1],x,d);
        for(int k=0;k<=c;k++){
            if(d==5)f5[c][k]=min(f5[c][k],pop(s[k])-1);
            else{
                g15[c][k]=min(g15[c][k],pop(s[k])-1);
                g5[c][k]=min(g5[c][k],pop((s[k]|(s[k]>>5)|(s[k]>>10))&31)-1);
            }
        }
    }
    for(int c=1;c<=5;c++)for(int a=0;a<=c;a++)for(int b=0;a+b<=c;b++){
        int e=c-a-b;array<int,3> v={a,b,e};
        if(v<array<int,3>{b,e,a}||v<array<int,3>{e,a,b})continue;
        Shape t{};t.c=v;t.s[0]=1;t.mixed=a!=c;int n=0;
        for(int j=0;j<3;j++)for(int i=0;i<v[j];i++)
            for(int k=++n;k;k--)t.s[k]|=rot(t.s[k-1],j,3);
        shapes[c].push_back(t);
    }
}
struct Fibre {int y,r,c;};
struct D {uint16_t val[16][15]{};};
int addpoint(D &d,int x,int y,int n){
    for(int k=min(15,n+1);k;k--)
        for(int t=0;t<15;t++)d.val[k][(t+y)%15]|=rot(d.val[k-1][t],x,15);
    return d.val[15][0]&1;
}
struct Aff {int a,b,d;};
auto start=chrono::steady_clock::now();
bool timedout=false;
ll allnodes=0;
struct Horizontal {
    vector<Fibre> f;
    vector<pair<int,int>> points;
    bool force(){
        // Maximum sum of restricted-sumset gains in F5, for a cancelling
        // occupancy in C15 (height) x C3 (horizontal residue).
        int best[16][15][3],next[16][15][3];
        for(auto &k:best)for(auto &h:k)fill(h,h+3,-1000);
        best[0][0][0]=0;
        for(auto [y,r,c]:f){
            for(auto &k:next)for(auto &h:k)fill(h,h+3,-1000);
            for(int k=0;k<=15;k++)for(int h=0;h<15;h++)for(int t=0;t<3;t++)
                if(best[k][h][t]>=0)for(int j=0;j<=c&&j+k<=15;j++){
                    int &v=next[k+j][(h+y*j)%15][(t+r*j)%3];
                    v=max(v,best[k][h][t]+f5[c][j]);
                }
            for(int k=0;k<=15;k++)for(int h=0;h<15;h++)copy(next[k][h],next[k][h]+3,best[k][h]);
        }
        return best[15][0][0]>=4;
    }
    int search(int i,const D &cur,int n,const vector<Aff>&stab){
        if(timedout)return -1;
        if((++allnodes&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>195){
            timedout=true;return -1;
        }
        if(i==(int)f.size()){
            if(n!=29)abort();
            cout<<"CANDIDATE";for(auto [x,y]:points)cout<<" "<<x<<","<<y;cout<<"\n";
            return 1;
        }
        auto [y,r,c]=f[i];
        for(int m=1;m<32;m++)if(pop(m)==c){
            vector<Aff> sub;bool canon=true;
            for(auto g:stab){
                int image=0;
                for(int h=0;h<5;h++)if(m>>h&1)image|=1<<((g.a*h+g.b+g.d*y)%5);
                if(image<m){canon=false;break;}
                if(image==m)sub.push_back(g);
            }
            if(!canon)continue;
            D v=cur;bool zero=false;int old=points.size(),nn=n;
            for(int h=0;h<5;h++)if(m>>h&1){
                int x=(10*r+6*h)%15;points.push_back({x,y});
                if(addpoint(v,x,y,nn++)){zero=true;break;}
            }
            int res=zero?0:search(i+1,v,nn,sub);
            points.resize(old);
            if(res)return res;
        }
        return 0;
    }
    int exact(){
        sort(f.begin(),f.end(),[](auto &a,auto &b){return a.c>b.c;});
        vector<Aff> sym;
        for(int a=1;a<5;a++)for(int b=0;b<5;b++)for(int d=0;d<5;d++)sym.push_back({a,b,d});
        D init;init.val[0][0]=1;return search(0,init,0,sym);
    }
};

using V=array<unsigned char,R>;
struct Oc {V k;};
struct Profile{
    int nr=0,c[R]{},y[R]{},seen[R]{},conflict[R]{};
    vector<Oc> cert;
    array<const Shape*,R> shape{};
    vector<const Shape*> options[R];
    map<string,int> valid;
    ll templates=0,labeled=0;
    void occup(int i,int rem,int h,int a,int b,V &k){
        if(i==nr){if(rem==0&&h%15==0&&a>=4&&b>=14)cert.push_back({k});return;}
        for(int j=0;j<=min(c[i],rem);j++){
            k[i]=j;occup(i+1,rem-j,h+j*y[i],a+g5[c[i]][j],b+g15[c[i]][j],k);
        }
    }
    string key(const V &z){
        string best(3*nr,char(127));
        for(int a=1;a<=2;a++)for(int b=0;b<3;b++)for(int d=0;d<3;d++){
            string key(3*nr,0);
            for(int i=0;i<nr;i++)for(int r=0;r<3;r++)
                key[3*i+(a*(r+z[i])+b+d*y[i])%3]=shape[i]->c[r];
            best=min(best,key);
        }
        return best;
    }
    void shifts(int i,V &z,const vector<int>&res){
        if(i<nr){
            int n=(shape[i]->c[0]==shape[i]->c[1]&&shape[i]->c[1]==shape[i]->c[2])?1:3;
            for(int j=0;j<n;j++){z[i]=j;shifts(i+1,z,res);}
            return;
        }
        for(size_t j=0;j<cert.size();j++){
            int t=0;for(int u=0;u<R;u++)t+=cert[j].k[u]*z[u];
            if(res[j]>>((3-t%3)%3)&1)return;
        }
        labeled++;valid[key(z)]++;
    }
    void assign(int i,int mixed){
        if(i<nr){
            for(auto s:options[i]){
                if(s->mixed&&(mixed&conflict[i]))continue;
                shape[i]=s;assign(i+1,mixed|(int(s->mixed)<<i));
            }
            return;
        }
        templates++;
        vector<int> res;res.reserve(cert.size());
        for(auto &o:cert){
            int w=1;
            for(int j=0;j<nr;j++)w=plus3[w][shape[j]->s[o.k[j]]];
            if(w==7)return;
            res.push_back(w);
        }
        V z{};shifts(0,z,res);
    }
    void run(U m){
        for(int y0=0;y0<15;y0++)if((m>>(4*y0))&15){
            if(nr>=R)abort();
            c[nr]=(m>>(4*y0))&15;y[nr++]=y0;
        }
        V k{};occup(0,15,0,0,0,k);
        mt19937 rng(154515);shuffle(cert.begin(),cert.end(),rng);
        for(auto &o:cert){
            int part=0;for(int i=0;i<nr;i++)if(o.k[i]&&o.k[i]<c[i])part|=1<<i;
            for(int i=0;i<nr;i++)if(part>>i&1){seen[i]|=1<<o.k[i];conflict[i]|=part;}
        }
        for(int i=0;i<nr;i++)for(auto &s:shapes[c[i]]){
            bool good=true;
            for(int k=1;k<c[i];k++)if((seen[i]>>k&1)&&s.s[k]==7)good=false;
            if(good)options[i].push_back(&s);
        }
        assign(0,0);
        ll forced=0,exact=0,open=0,found=0,rawforce=0,rawexact=0;ll base=allnodes;
        for(auto &[key,w]:valid){
            Horizontal h;
            for(int i=0;i<nr;i++)for(int r=0;r<3;r++)if(key[3*i+r])
                h.f.push_back({y[i],r,int(key[3*i+r])});
            if(h.force()){forced++;rawforce+=w;continue;}
            int a=h.exact();
            if(a==0){exact++;rawexact+=w;}
            else if(a==1)found++;
            else {
                if(open<20){cout<<"OPEN "<<hex<<m<<dec<<" fibres";
                    for(auto [y,r,c]:h.f)cout<<" "<<y<<","<<r<<","<<c;cout<<"\n";}
                open++;
            }
        }
        cout<<"mask "<<hex<<m<<dec<<" qualifying_occupancies "<<cert.size()
            <<" shape_leaves "<<templates<<" mod3_refinements "<<labeled<<" mod3_orbits "<<valid.size()
            <<" forced_by_F5 "<<forced<<" raw "<<rawforce<<" excluded_by_exact_F5 "<<exact
            <<" raw "<<rawexact<<" unresolved "<<open<<" candidates "<<found<<" search_nodes "<<allnodes-base<<endl;
    }
};
int main(int argc,char **argv){
    setup();
    for(int i=1;i<argc;i++){Profile p;p.run(strtoull(argv[i],nullptr,10));}
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path/"h.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-march=native","-std=c++17",str(path/"h.cpp"),"-o",str(path/"h")],check=True)
    t = time.monotonic()
    out = subprocess.check_output([str(path/"h"), *map(str,profiles)],text=True)
    print(out,end="")
    for line in out.splitlines():
        if line.startswith("CANDIDATE "):
            pts = [tuple(map(int,s.split(","))) for s in line.split()[1:]]
            assert len(pts)==len(set(pts))==29
            p = [[0]*225 for _ in range(16)]
            p[0][0] = 1
            for x,y in pts:
                for k in range(15,0,-1):
                    for h,v in enumerate(p[k-1]):
                        a,b = divmod(h,15)
                        p[k][15*((a+x)%15)+(b+y)%15] += v
            assert sum(p[15]) == math.comb(29,15)
            print("Independent integer subset DP: N =",p[15][0],"coordinates",sorted(pts))
            assert p[15][0]==0
    print("Native seconds:",round(time.monotonic()-t,2))
```
