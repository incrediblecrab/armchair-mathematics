```python
# Use all joint escape patterns for a fixed seam word, rather than a fixed
# division of the obligations. Compose the resulting Pareto-minimal tables.
import subprocess, tempfile, shutil
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned; using B=uint8_t; using M=uint64_t; using Row=uint16_t;
using Rel=vector<Row>;
constexpr int K=16;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
struct G{
    int n=0;B d[K]{},r[K][K]{};U N[K]{};
    void add(int v,int a){r[v][d[v]++]=a;}
    int pos(int v,int a)const{for(int j=0;j<d[v];++j)if(r[v][j]==a)return j;abort();}
    void ins(int v,int j,int a){
        for(int k=d[v];k>j;--k)r[v][k]=r[v][k-1];r[v][j]=a;++d[v];
    }
    void check(){
        int sum=0;
        for(int v=0;v<n;++v){
            N[v]=0;sum+=d[v];assert(d[v]>=4);
            for(int j=0;j<d[v];++j){
                int a=r[v][j],b=r[v][(j+1)%d[v]];
                assert(a<n && a!=v && !(N[v]&bit(a)));N[v]|=bit(a);
                assert(r[a][(pos(a,b)+1)%d[a]]==v);
            }
        }assert(sum==6*n-12);
    }
    G split(int v,int i,int j)const{
        G b=*this;int w=b.n++,a=r[v][i],c=r[v][j];b.d[v]=0;
        for(int z=0;z<=i;++z)b.add(v,r[v][z]);b.add(v,w);
        for(int z=j;z<d[v];++z)b.add(v,r[v][z]);
        for(int z=i;z<=j;++z)b.add(w,r[v][z]);b.add(w,v);
        b.ins(a,pos(a,v),w);b.ins(c,pos(c,v)+1,w);
        for(int z=i+1;z<j;++z){int u=r[v][z];b.r[u][pos(u,v)]=w;}return b;
    }
    string rooted(int v,int j,int s)const{
        B ord[K]{},par[K]{},ix[K];fill(ix,ix+n,255);
        ord[0]=v;par[v]=r[v][j];ix[v]=0;int m=1;
        string out;out.reserve(7*n);
        for(int k=0;k<m;++k){
            int u=ord[k],i=pos(u,par[u]);out+=char(d[u]);
            for(int z=0;z<d[u];++z){
                int a=r[u][i];if(ix[a]==255){ix[a]=m;ord[m++]=a;par[a]=u;}
                out+=char(ix[a]);i+=s;if(i<0)i+=d[u];if(i==d[u])i=0;
            }
        }assert(m==n);return out;
    }
    string canon()const{
        int md=*min_element(d,d+n);assert(md<=5);M best=~M(0);string ans;
        for(int v=0;v<n;++v)if(d[v]==md)
            for(int j=0;j<md;++j)for(int s:{1,-1}){
                M w=0;int i=j;
                for(int k=0;k<md;++k){
                    w=w*32+d[r[v][i]];i+=s;if(i<0)i+=md;if(i==md)i=0;
                }if(w>best)continue;
                string t=rooted(v,j,s);
                if(w<best || ans.empty() || t<ans){best=w;ans=move(t);}
            }return ans;
    }
};
struct Port{int d,i,s,l[6],r[6];};
const int P[2][4]={{0,2,1,3},{0,2,3,1}};
int img[2][16];
struct Word{
    string w;int k;vector<pair<int,int>> Q;
    Word(string a):w(a){
        int t=w.size()-1;
        for(int j=1;j<=t;++j){
            U b=bit(w[j-1]-'0');if(j<t)b|=bit(w[j+1]-'0');
            for(int q=0;q<16;++q)if(pc(q)==2 && (b&q)==b)Q.emplace_back(j,q);
        }k=Q.size();assert(k<=8);
    }
};
M contained[64][16][64];
void init(){
    for(int q=0;q<16;++q){
        M singles[6][64]{};
        for(int x=0;x<4096;++x)for(int j=0;j<6;++j)
            if(q&bit((x>>(2*j))&3))singles[j][x>>6]|=M(1)<<(x&63);
        for(int block=0;block<64;++block){
            contained[0][q][block]=~M(0);
            for(int S=1;S<64;++S)
                contained[S][q][block]=contained[S&(S-1)][q][block]&singles[lo(S)][block];
        }
    }
    for(int g=0;g<2;++g)for(int q=0;q<16;++q)for(int c=0;c<4;++c)
        if(q&bit(c))img[g][q]|=bit(P[g][c]);
}
bool subset(U a,U b){return !(a&~b);}
bool covered(const Rel &r,Row x){
    for(auto y:r)if(subset(y,x))return true;return false;
}
void add(Rel &r,Row x){
    if(covered(r,x))return;
    r.erase(remove_if(r.begin(),r.end(),[&](Row y){return subset(x,y);}),r.end());
    r.push_back(x);
}
// Inclusion is for upward closures: fewer failures is always better.
bool leq(const Rel &a,const Rel &b){for(auto x:a)if(!covered(b,x))return false;return true;}
struct Table{
    const M *off[48],*port[16];int no=0,np=0,shift[16];U forced=0;
    Rel res;int witness[65536/4]; // only the first 2^(2k) entries can be used
    void walk(M cand,int b,int z,U fail){
        if(!cand || covered(res,fail))return;
        while(z<np){
            M miss=port[z][b]&cand;
            U extra=bit(shift[z++]);if(!miss)continue;
            if(miss!=cand)walk(cand^miss,b,z,fail);
            fail|=extra;if(covered(res,fail))return;cand=miss;
        }
        add(res,fail);assert(fail<16384);
        witness[fail]=64*b+__builtin_ctzll(cand);
    }
    Rel run(const G &g,const Port &p,const Word &W,int step){
        int t=W.w.size()-1,k=W.k;U cls[4]{};
        cls[0]=bit(p.l[0]);
        for(int j=1;j<=t;++j){
            cls[W.w[j]-'0']|=bit(p.l[j]);
            cls[P[step][W.w[j]-'0']]|=bit(p.r[j]);
        }
        U free=(bit(g.n)-1)&~(bit(p.d)|cls[0]|cls[1]|cls[2]|cls[3]);
        int nf=pc(free);assert(nf<=6);
        U pins[K]{},S[K]{};
        for(int v=0;v<g.n;++v){
            for(int c=0;c<4;++c)if(cls[c]&g.N[v])pins[v]|=bit(c);
            int i=0;for(U u=free;u;u&=u-1,++i)if(g.N[v]&bit(lo(u)))S[v]|=bit(i);
        }
        for(U u=free;u;u&=u-1){
            int v=lo(u);
            for(int q:{3,5,6,9,10,12})if(subset(pins[v],q)){
                if(!S[v])return {};
                off[no++]=contained[S[v]][q];
            }
        }
        for(int side=0;side<2;++side)for(int i=0;i<k;++i){
            auto [j,q]=W.Q[i];int v=side?p.r[j]:p.l[j];if(side)q=img[step][q];
            if(!subset(pins[v],q))continue;
            if(!S[v]){forced|=bit(side*k+i);continue;}
            shift[np]=side*k+i;port[np++]=contained[S[v]][q];
        }
        int count=1<<(2*nf),blocks=(count+63)/64;
        M active=count<64?(M(1)<<count)-1:~M(0);
        for(int b=0;b<blocks;++b){
            M ok=active;for(int z=0;ok && z<no;++z)ok&=~off[z][b];
            walk(ok,b,0,forced);
            if(res.size()==1 && res[0]==forced)break;
        }
        for(Row row:res){
            int C[K],x=witness[row];fill(C,C+K,-1);
            for(int c=0;c<4;++c)for(U u=cls[c];u;u&=u-1)C[lo(u)]=c;
            for(U u=free;u;u&=u-1){C[lo(u)]=x&3;x>>=2;}
            U nb[K]{};
            for(int v=0;v<g.n;++v)if(v!=p.d){
                for(int j=0;j<g.d[v];++j){int a=g.r[v][j];if(a!=p.d)nb[v]|=bit(C[a]);}
                if(free&bit(v))assert(pc(nb[v])>=3);
            }
            assert(C[p.l[0]]==0 && (nb[p.l[0]]&6)==6);
            U actual=0;
            for(int i=0;i<k;++i){
                auto [j,q]=W.Q[i];assert(C[p.l[j]]==W.w[j]-'0' &&
                                          C[p.r[j]]==P[step][W.w[j]-'0']);
                if(subset(nb[p.l[j]],q))actual|=bit(i);
                if(subset(nb[p.r[j]],img[step][q]))actual|=bit(k+i);
            }assert(actual==row);
        }
        sort(res.begin(),res.end());return move(res);
    }
};
struct Element{Rel r;string origin;};
bool keep(vector<Element>&v,Element e){
    for(auto &a:v)if(leq(a.r,e.r))return false;
    v.erase(remove_if(v.begin(),v.end(),[&](const Element&a){return leq(e.r,a.r);}),v.end());
    v.push_back(move(e));return true;
}
Rel compose(const Rel &a,const Rel &b,int k){
    Rel r;U mask=bit(k)-1;
    for(U x:a)for(U y:b)if(!((x>>k)&y&mask))add(r,(x&mask)|(y&~mask));
    sort(r.begin(),r.end());return r;
}
bool trace(const Rel &a,int k){
    for(U x:a)if(!((x>>k)&x&(bit(k)-1)))return true;
    return false;
}
void show(const Element&e){
    cout<<e.origin<<" [";
    for(size_t i=0;i<e.r.size();++i)cout<<(i?",":"")<<e.r[i];
    cout<<"]";
}
void closure(vector<Element> v,int k){
    cout<<"minimal sector-step types "<<v.size()<<endl;
    if(v.size()<=60)for(auto &a:v){show(a);cout<<"\n";}
    for(auto &a:v)if(!trace(a.r,k)){cout<<"no one-step trace: ";show(a);cout<<endl;return;}
    unsigned long long probes=0;
    for(int round=1;round<=15;++round){
        auto old=v;int inserted=0;
        for(auto &a:old)for(auto &b:old){
            ++probes;auto c=compose(a.r,b.r,k);
            if(!trace(c,k)){
                cout<<"restricted product without trace: ";show(a);cout<<" times ";show(b);
                cout<<" => ";show({c,"product"});cout<<endl;return;
            }
            inserted+=keep(v,{move(c),"("+a.origin+";"+b.origin+")"});
        }
        cout<<"closure round "<<round<<" inserted "<<inserted<<" surviving types "<<v.size()<<endl;
        if(!inserted){cout<<"ALL MIXED RINGS CERTIFIED; product probes "<<probes<<endl;return;}
        if(v.size()>1000){cout<<"closure size limit"<<endl;return;}
    }
    cout<<"closure round limit"<<endl;
}
int main(){
    init();Word A("01201"),B_("011001");Word *W[6]={nullptr,nullptr,nullptr,nullptr,&A,&B_};
    vector<Element> base[6];unsigned long long sectors[6]{},rows[6]{},direct[6]{};
    G o;o.n=6;
    for(int j=0;j<4;++j){
        o.add(0,2+j);o.add(1,2+(4-j)%4);
        for(int u:{2+(j+1)%4,0,2+(j+3)%4,1})o.add(2+j,u);
    }
    vector<G> lev={o};int spheres=0;
    for(int n=6;n<=16;++n){
        unordered_set<string> keys;vector<G> next;int idx=-1;
        for(auto &g:lev){
            ++idx;++spheres;g.check();
            for(int d=0;d<n;++d){
                int len=g.d[d];if(len<9)continue;
                for(int i=0;i<len;++i)for(int s:{1,-1}){
                    Port p{};p.d=d;p.i=i;p.s=s;p.l[0]=p.r[0]=g.r[d][i];U L=0,R=0;
                    for(int t=1;t<=5 && 2*t<len;++t){
                        int a=g.r[d][(i+t*s+len)%len],b=g.r[d][(i-t*s+len)%len];
                        if((g.N[a]&L)||(g.N[b]&R))break;
                        L|=bit(p.l[t-1]);R|=bit(p.r[t-1]);p.l[t]=a;p.r[t]=b;
                        if(t<4)continue;++sectors[t];
                        for(int step=0;step<2;++step){
                            Table tab;auto r=tab.run(g,p,*W[t],step);rows[t]+=r.size();
                            direct[t]+=(r.size()==1 && r[0]==0);
                            string origin=to_string(n)+":"+to_string(idx)+":"+to_string(d)+":"+
                                to_string(i)+":"+to_string(s)+":"+to_string(step);
                            keep(base[t],{move(r),move(origin)});
                        }
                    }
                }
            }
            if(n<16)for(int v=0;v<n;++v)for(int i=0;i<g.d[v];++i)
                for(int j=i+2;j<g.d[v];++j)if(j-i!=g.d[v]-1){
                    G b=g.split(v,i,j);if(keys.insert(b.canon()).second)next.push_back(b);
                }
        }lev.swap(next);
    }
    assert(spheres==38970 && sectors[4]==261712 && sectors[5]==15058);
    for(int t:{4,5}){
        cout<<"edges "<<t<<" word "<<W[t]->w<<" sectors "<<sectors[t]<<" steps 2, Pareto rows "
            <<rows[t]<<" tables containing (0,0) "<<direct[t]<<endl;
        closure(base[t],W[t]->k);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="escape-product-") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","run.cpp","-o","run"],
                   cwd=p,check=True)
    subprocess.run(["./run"],cwd=p,check=True,timeout=275)
```
