```python
from pathlib import Path
import tempfile, subprocess

# Test the adaptive pentagon certificate on the whole deletion census,
# not just the representatives of minimal all-low tables.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
using G=array<U,16>;
using P=vector<U>;
int fst(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}
void toggle(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
U adj(const G&g,U s){U t=0;for(;s;s&=s-1)t|=g[fst(s)];return t;}
string encode(const G&g,const vector<int>&v){
    string s(1,char(63+v.size()));int z=0,k=0;
    for(int j=1;j<(int)v.size();j++)for(int i=0;i<j;i++){
        z=2*z+((g[v[j]]>>v[i])&1);if(++k==6){s+=char(63+z);z=k=0;}
    }
    if(k)s+=char(63+(z<<(6-k)));return s;
}
G decode(const string&s){
    G g{};int n=s[0]-63,k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
        if((s[1+k/6]-63)>>(5-k%6)&1)toggle(g,i,j);
    return g;
}
string visit(const G&g,P p){
    for(size_t j=0;j<p.size();j++){
        U spl=p[j];bool split=false;P q;
        for(U c:p){
            if(!(c&(c-1))){q.push_back(c);continue;}
            U a[4]={};for(U z=c;z;z&=z-1)a[pop(g[fst(z)]&spl)]|=z&-z;
            int k=0;for(U h:a)if(h){q.push_back(h);++k;}split|=k>1;
        }
        if(split){p.swap(q);j=size_t(-1);}
    }
    int b=-1;
    for(int i=0;i<(int)p.size();i++)if(pop(p[i])>1 && (b<0 || pop(p[i])<pop(p[b])))b=i;
    if(b<0){vector<int> v;for(U a:p)v.push_back(fst(a));return encode(g,v);}
    U done=0;string best;
    for(U z=p[b];z;z&=z-1){
        U a=z&-z;int v=fst(a);bool skip=false;
        for(U t=done;t;t&=t-1)if(!((g[fst(t)]^g[v])&~(a|(t&-t)))){skip=true;break;}
        if(skip)continue;
        done|=a;auto q=p;q[b]^=a;q.insert(q.begin()+b,a);
        string s=visit(g,q);if(best.empty()||s<best)best=s;
    }
    return best;
}
string canon(const G&g,int n){
    map<array<int,6>,U> groups;
    for(int i=0;i<n;i++){
        U seen=1u<<i,l=seen;array<int,6> key{};
        for(int r=0;r<3;r++){
            l=adj(g,l)&~seen;seen|=l;int e=0;
            for(U z=l;z;z&=z-1)e+=pop(g[fst(z)]&l);
            key[2*r]=pop(l);key[2*r+1]=e;
        }
        groups[key]|=1u<<i;
    }
    P p;for(auto kv:groups)p.push_back(kv.second);
    return visit(g,p);
}
void grow(vector<set<string>>&base,int n){
    for(auto&s:base[n]){
        G g=decode(s);vector<pair<int,int>> es;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)es.emplace_back(i,j);
        for(int i=0;i<(int)es.size();i++){
            auto [a,b]=es[i];
            for(int j=0;j<i;j++){
                auto [c,d]=es[j];G h=g;
                toggle(h,a,b);toggle(h,c,d);toggle(h,a,n);toggle(h,b,n);
                toggle(h,c,n+1);toggle(h,d,n+1);toggle(h,n,n+1);
                base[n+2].insert(canon(h,n+2));
            }
            if(n+4<=16){
                G h=g;toggle(h,a,b);toggle(h,a,n);toggle(h,b,n+1);
                for(int t=n;t<n+2;t++){toggle(h,t,n+2);toggle(h,t,n+3);}
                toggle(h,n+2,n+3);base[n+4].insert(canon(h,n+4));
            }
            if(n+6<=16){
                G h=g;toggle(h,a,b);toggle(h,a,n);toggle(h,b,n);toggle(h,n,n+1);
                toggle(h,n+1,n+2);toggle(h,n+1,n+3);
                for(int x=n+2;x<n+6;x++)for(int y=n+2;y<x;y++)
                    if(x!=n+3||y!=n+2)toggle(h,x,y);
                base[n+6].insert(canon(h,n+6));
            }
        }
    }
}

using Mat=array<U,24>;
struct R{Mat r{};int sz=0;array<int,3>w{};};
using Chain=vector<R>;
Chain single[4];
int fixedc[]={2,6,21,17};
vector<string> catalog;
int sizeOf(const Mat&a){int s=0;for(U r:a)s+=pop(r);return s;}
bool sub(const Mat&a,const Mat&b){for(int i=0;i<24;i++)if(a[i]&~b[i])return false;return true;}
void insertMin(Chain&ch,const R&m){
    for(auto&z:ch)if(z.sz<=m.sz && sub(z.r,m.r))return;
    ch.erase(remove_if(ch.begin(),ch.end(),[&](const R&z){return z.sz>m.sz && sub(m.r,z.r);}),ch.end());
    ch.push_back(m);
}
int state(int k,int c,int d){
    if(k==2)return 12+d-1;
    if(k==3)return 15+c-1;
    return k*6+(c-1)*3+d-1;
}
U supp[17],suppUnion[1<<17],accept[24];
unsigned char signsOK[8][8];
void init(){
    for(int x=0;x<8;x++)for(int y=0;y<8;y++)for(int p=0;p<4;p++){
        int b=2*p;
        if((!(x&b)&&!(y&~b))||(!(y&b)&&!(x&~b)))signsOK[x][y]|=1<<p;
    }
    for(int k=0;k<4;k++)for(int c=0;c<3;c++)for(int d=0;d<4;d++){
        if((c==0)!=(k==2)||(d==0)!=(k==3))continue;
        int s=state(k,c,d);
        for(int i=0;i<24;i++)if((k>=2 || k==i/12) && c>=(i%12)/4 && d>=i%4){
            supp[s]|=1u<<i;accept[i]|=1u<<s;
        }
    }
    for(U m=1;m<(1<<17);m++)suppUnion[m]=supp[fst(m)]|suppUnion[m&(m-1)];
}
struct Pack{U m;int depth;};
void packs(const array<G,4>&ball,int r,U av,U used,vector<Pack>&out){
    int depth=0;
    for(int i=2;i>=0;i--){
        int e=0;while(e<r && !(ball[e][i]&used))++e;
        depth=depth*(r+1)+e;
    }
    out.push_back({used,depth});
    while(av){U b=av&-av;av^=b;packs(ball,r,av&~ball[r][fst(b)],used|b,out);}
}
int low(const G&g,U rem){
    int ok=15;
    while(rem && ok){
        U l=rem&-rem,side[2]={};int s=0;
        while(l){
            side[s]|=l;rem^=l;U t=adj(g,l);
            if(t&side[s])return 0;
            l=t&rem;s^=1;
        }
        ok&=signsOK[side[0]&7][side[1]&7];
    }
    return ok;
}
int tabulate(const G&g,int n,int id){
    U full=(1u<<n)-1;
    array<G,4> ball{};
    for(int i=0;i<n;i++){
        ball[0][i]=1u<<i;
        for(int j=1;j<4;j++)ball[j][i]=ball[j-1][i]|adj(g,ball[j-1][i]);
    }
    vector<Pack>cs,ds;packs(ball,2,full,0,cs);packs(ball,3,full,0,ds);
    vector<unsigned char> memo(1<<n,255);
    unsigned char patterns[27][64]={};
    for(auto c:cs)for(auto d:ds)if(!(c.m&d.m)){
        auto& m=memo[full^c.m^d.m];if(m==255)m=low(g,full^c.m^d.m);
        patterns[c.depth][d.depth]|=m;
    }
    // sig[k][a][b] is the mask of simultaneously attainable states of
    // spoke k when the next two cyclically indexed ports have states a,b.
    U sig[3][17][17]={};
    for(int cd=0;cd<27;cd++)for(int dd=0;dd<64;dd++)if(patterns[cd][dd]){
        for(int b=0;b<8;b++){
            int p=((b&1)?(b^7):b)/2;
            if(!(patterns[cd][dd]>>p&1))continue;
            int x=cd,y=dd,s[3];
            for(int i=0;i<3;i++){
                int c=x%3,d=y%4;x/=3;y/=4;
                s[i]=state(!c?2:!d?3:(b>>i&1),c,d);
            }
            for(int i=0;i<3;i++)sig[i][s[(i+1)%3]][s[(i+2)%3]]|=1u<<s[i];
        }
    }
    int nt=0;for(auto&row:sig[0])for(U v:row)nt+=pop(v);
    for(int k=0;k<3;k++)for(int f=0;f<4;f++){
        U sides[2][17]={},req=accept[fixedc[f]];
        for(int a=0;a<17;a++)for(int b=0;b<17;b++)if(sig[k][a][b]&req){
            sides[0][a]|=1u<<b;sides[1][b]|=1u<<a;
        }
        for(int rev=0;rev<2;rev++){
            R m;m.w[0]=6*id+2*k+rev;
            for(int a=0;a<17;a++)if(sides[rev][a]){
                U rights=suppUnion[sides[rev][a]];
                for(U z=supp[a];z;z&=z-1)m.r[23-fst(z)]|=rights;
            }
            m.sz=sizeOf(m.r);insertMin(single[f],m);
        }
    }
    return nt;
}
Chain prod(const Chain&a,const Chain&b,int alen){
    Chain out;
    for(auto&x:a)for(auto&y:b){
        R z;z.w=x.w;z.w[alen]=y.w[0];
        for(int i=0;i<24;i++)for(U s=x.r[i];s;s&=s-1)z.r[i]|=y.r[fst(s)];
        z.sz=sizeOf(z.r);insertMin(out,z);
        if(z.sz==0)return out;
    }
    return out;
}
string label(int w){
    int shift=(w%6)/2,rev=w%2,r=w/6;
    int a=(shift+1)%3,b=(shift+2)%3;
    if(rev)swap(a,b);
    return catalog[r/16]+":"+to_string(r%16)+":"+to_string(a)+to_string(b)+to_string(shift);
}
void certify(array<int,5>w){
    auto l=prod(single[w[0]],single[w[1]],1);
    auto h=prod(single[w[2]],single[w[3]],1);
    auto r=prod(h,single[w[4]],2);
    int mn=577;array<int,5> worst{};
    for(auto&y:r){
        Mat tr{};for(int i=0;i<24;i++)for(U b=y.r[i];b;b&=b-1)tr[fst(b)]|=1u<<i;
        for(auto&x:l){
            int n=0;for(int i=0;i<24;i++)n+=pop(tr[i]&x.r[i]);
            if(n<mn){mn=n;worst={x.w[0],x.w[1],y.w[0],y.w[1],y.w[2]};}
        }
        if(!mn)break;
    }
    cout<<"cycle";for(int t:w)cout<<" "<<fixedc[t];
    cout<<" minimal products "<<l.size()<<" "<<r.size()<<" min closing pairs "<<mn<<endl;
    if(!mn){cout<<"failed fixed-spoke word only";for(int v:worst)cout<<" "<<label(v);cout<<endl;}
}
int main(){
    init();
    vector<set<string>> base(17);G g0{};
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)toggle(g0,i,j);
    base[4].insert(canon(g0,4));auto start=chrono::steady_clock::now();
    for(int n=4;n<=16;n+=2){
        int roots=0,lo=4914,hi=0;long long total=0;
        for(auto&s:base[n]){
            int gi=catalog.size();catalog.push_back(s);G g=decode(s);
            for(int v=0;v<n;v++){
                U ports=g[v];if(adj(g,ports)&ports)continue;
                vector<int>a;for(U z=ports;z;z&=z-1)a.push_back(fst(z));
                for(int j=0;j<n;j++)if(j!=v && !(ports>>j&1))a.push_back(j);
                G h{};for(int i=0;i<n-1;i++)for(int j=0;j<i;j++)if(g[a[i]]>>a[j]&1)toggle(h,i,j);
                U seen=1,t;while((t=seen|adj(h,seen))!=seen)seen=t;
                if(pop(seen)!=n-1)continue;
                int nt=tabulate(h,n-1,16*gi+v);
                roots++;lo=min(lo,nt);hi=max(hi,nt);total+=nt;
            }
        }
        cout<<"n "<<n<<" bases "<<base[n].size()<<" roots "<<roots<<" triples min/max/total "
            <<(roots?lo:0)<<" "<<hi<<" "<<total<<" cumulative rim antichains";
        for(auto&c:single)cout<<" "<<c.size();
        cout<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        if(n>=12){certify({0,0,0,0,1});certify({2,2,3,2,2});}
        if(n<16)grow(base,n);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="port-certificate-") as tmp:
    path=Path(tmp)
    (path/"run.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","run.cpp","-o","run"],cwd=path,check=True)
    try:
        r=subprocess.run(["./run"],cwd=path,capture_output=True,text=True,timeout=277,check=True)
        print(r.stdout,end="")
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(),end="")
        print("Time limit; only completed tests count.")
```
