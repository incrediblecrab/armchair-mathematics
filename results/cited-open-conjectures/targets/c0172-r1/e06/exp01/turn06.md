```python
# Verify the full-union templates on the entire split-sphere corpus.
# If a template fails, use the actual failing sectors to screen alternatives.
import subprocess, tempfile, shutil
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned; using B=uint8_t; using M=uint64_t;
constexpr int K=16;
U bit(int v){return 1u<<v;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
struct G{
    int n=0; B d[K]{},r[K][K]{}; U N[K]{};
    void add(int v,int a){r[v][d[v]++]=a;}
    int pos(int v,int a)const{for(int j=0;j<d[v];++j)if(r[v][j]==a)return j;abort();}
    void ins(int v,int j,int a){
        for(int k=d[v];k>j;--k)r[v][k]=r[v][k-1];
        r[v][j]=a;++d[v];
    }
    void finish(){
        int sum=0;
        for(int v=0;v<n;++v){
            N[v]=0;sum+=d[v];assert(d[v]>=4);
            for(int j=0;j<d[v];++j){
                int a=r[v][j],b=r[v][(j+1)%d[v]];
                assert(a<n && a!=v && !(N[v]&bit(a)));N[v]|=bit(a);
                assert(r[a][(pos(a,b)+1)%d[a]]==v);
            }
        }
        assert(sum==6*n-12);
    }
    G split(int v,int i,int j)const{
        G b=*this;int w=b.n++,a=r[v][i],c=r[v][j];b.d[v]=0;
        for(int z=0;z<=i;++z)b.add(v,r[v][z]);
        b.add(v,w);for(int z=j;z<d[v];++z)b.add(v,r[v][z]);
        for(int z=i;z<=j;++z)b.add(w,r[v][z]);
        b.add(w,v);b.ins(a,pos(a,v),w);b.ins(c,pos(c,v)+1,w);
        for(int z=i+1;z<j;++z){int u=r[v][z];b.r[u][pos(u,v)]=w;}
        return b;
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
        }return out;
    }
    string canon()const{
        int md=*min_element(d,d+n);assert(md<=5);
        M best=~M(0);string ans;
        for(int v=0;v<n;++v)if(d[v]==md)
            for(int j=0;j<md;++j)for(int s:{1,-1}){
                M w=0;int i=j;
                for(int k=0;k<md;++k){
                    w=w*32+d[r[v][i]];i+=s;if(i<0)i+=md;if(i==md)i=0;
                }
                if(w>best)continue;
                string t=rooted(v,j,s);
                if(w<best || ans.empty() || t<ans){best=w;ans=move(t);}
            }
        return ans;
    }
};
struct Port{int id;B d,l[7],r[7];};
vector<G> lib;
vector<Port> data_[7];
void generate(){
    G o;o.n=6;
    for(int j=0;j<4;++j){
        o.add(0,2+j);o.add(1,2+(4-j)%4);
        for(int u:{2+(j+1)%4,0,2+(j+3)%4,1})o.add(2+j,u);
    }
    vector<G> lev={o};
    for(int n=6;n<=16;++n){
        unordered_set<string> keys;vector<G> next;
        for(auto &g:lev){
            g.finish();int id=lib.size();lib.push_back(g);
            for(int d=0;d<n;++d){
                int k=g.d[d];assert(k<=14);if(k<7)continue;
                for(int i=0;i<k;++i)for(int s:{1,-1}){
                    Port p{};p.id=id;p.d=d;p.l[0]=p.r[0]=g.r[d][i];U L=0,R=0;
                    for(int t=1;2*t<k && t<=5;++t){
                        int a=g.r[d][(i+t*s+k)%k],b=g.r[d][(i-t*s+k)%k];
                        if((g.N[a]&L)||(g.N[b]&R))break;
                        L|=bit(p.l[t-1]);R|=bit(p.r[t-1]);
                        p.l[t]=a;p.r[t]=b;if(t>=3)data_[t].push_back(p);
                    }
                }
            }
            if(n<16)for(int v=0;v<n;++v)for(int i=0;i<g.d[v];++i)
                for(int j=i+2;j<g.d[v];++j)if(j-i!=g.d[v]-1){
                    G b=g.split(v,i,j);if(keys.insert(b.canon()).second)next.push_back(b);
                }
        }lev.swap(next);
    }
    assert(lib.size()==38970 && data_[3].size()==1546782 &&
           data_[4].size()==261712 && data_[5].size()==15058);
    cout<<"sphere rotations and oriented port counts reproduced"<<endl;
}
// Numbered label changes: 0=(12), 1=(123), 2=(132), 3=(13), 4=id.
const int perm[5][4]={{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1},{0,1,2,3}};
int image[5][16];
struct Template{
    string w;int side,a,b;vector<pair<int,int>> Q;
    Template(string word,int z,int A,int B_):w(word),side(z),a(A),b(B_){
        for(int j=1;j<(int)w.size();++j){
            U base=bit(w[j-1]-'0');
            if(j+1<(int)w.size())base|=bit(w[j+1]-'0');
            for(int q=0;q<16;++q)if(pc(q)==2 && (base&q)==base)Q.emplace_back(j,q);
        }
    }
};
struct CSP{
    M sat[K][4]{},due[K]{},all=0;
    int C[K],ord[K],k=0,nc=0;U cls[4]{};
    bool dfs(int i,M need){
        if(!need){for(;i<k;++i)C[ord[i]]=0;return true;}
        if(i==k)return false;
        int v=ord[i];
        for(int j=0;j<4;++j){
            int c=(v+j+i)&3;M rest=need&~sat[v][c];
            if(!(rest&due[i]) && dfs(i+1,rest)){C[v]=c;return true;}
        }
        return false;
    }
    bool run(const Port &p,const Template &T,int g){
        const G &G=lib[p.id];int t=T.w.size()-1;
        auto put=[&](int v,int c){cls[c]|=bit(v);C[v]=c;};
        put(p.l[0],0);
        for(int j=1;j<=t;++j){int c=T.w[j]-'0';put(p.l[j],c);put(p.r[j],perm[g][c]);}
        U free=(bit(G.n)-1)&~(bit(p.d)|cls[0]|cls[1]|cls[2]|cls[3]);
        U S[64];int forbidden[64];
        auto escape=[&](int v,int q){
            U ns=G.N[v]&~bit(p.d);
            for(int c=0;c<4;++c)if(!(q&bit(c)) && (ns&cls[c]))return true;
            if(!(ns&free))return false;
            assert(nc<63);S[nc]=ns&free;forbidden[nc++]=q;return true;
        };
        for(int i=0;i<(int)T.Q.size();++i){
            auto [j,q]=T.Q[i];
            if(T.side&bit(i)){if(!escape(p.l[j],q))return false;}
            else if(!escape(p.r[j],image[g][q]))return false;
        }
        for(U vs=free;vs;vs&=vs-1)for(int q:{3,5,6,9,10,12})
            if(!escape(lo(vs),q))return false;
        int score[K]{};
        for(int z=0;z<nc;++z){
            M b=M(1)<<z;all|=b;
            for(U vs=S[z];vs;vs&=vs-1){
                int v=lo(vs);score[v]+=24/pc(S[z]);
                for(int c=0;c<4;++c)if(!(forbidden[z]&bit(c)))sat[v][c]|=b;
            }
        }
        for(U vs=free;vs;vs&=vs-1)ord[k++]=lo(vs);
        sort(ord,ord+k,[&](int x,int y){return score[x]>score[y];});
        M used=0;for(int i=k-1;i>=0;--i){
            M here=0;for(int c=0;c<4;++c)here|=sat[ord[i]][c];
            due[i]=here&~used;used|=here;
        }
        assert(used==all);
        if(!dfs(0,all))return false;
        // Verify the decoded coloring directly, not the compiled clauses.
        U nb[K]{};
        for(int v=0;v<G.n;++v)if(v!=p.d){
            for(int i=0;i<G.d[v];++i){int u=G.r[v][i];if(u!=p.d)nb[v]|=bit(C[u]);}
            if(free&bit(v))assert(pc(nb[v])>=3);
        }
        assert(C[p.l[0]]==0 && (nb[p.l[0]]&bit(1)) && (nb[p.l[0]]&bit(perm[g][1])));
        for(int j=1;j<=t;++j)
            assert(C[p.l[j]]==T.w[j]-'0' && C[p.r[j]]==perm[g][T.w[j]-'0']);
        for(int i=0;i<(int)T.Q.size();++i){
            auto [j,q]=T.Q[i];
            if(T.side&bit(i))assert(nb[p.l[j]]&~U(q));
            else assert(nb[p.r[j]]&~U(image[g][q]));
        }
        return true;
    }
};
bool works(const Port &p,const Template &T){
    CSP a,b;return a.run(p,T,T.a) && b.run(p,T,T.b);
}
void print(const Template &T){
    cout<<" W="<<T.w<<" steps="<<T.a<<","<<T.b<<" left={";
    for(int i=0;i<(int)T.Q.size();++i)if(T.side&bit(i))
        cout<<"("<<T.Q[i].first<<","<<T.Q[i].second<<")";
    cout<<"}";
}
void test(int t){
    auto &D=data_[t];mt19937 rng(17011+t);
    vector<int> hard,randoms;
    for(int n=6;n<=16;++n){
        int count=0;vector<int> s;
        for(int i=0;i<(int)D.size();++i)if(lib[D[i].id].n==n){
            if(++count<=48)s.push_back(i);
            else{int h=uniform_int_distribution<int>(0,count-1)(rng);if(h<48)s[h]=i;}
        }
        randoms.insert(randoms.end(),s.begin(),s.end());
    }
    Template first(t==3?"0122":t==4?"01201":"011001",t==4?5:1,0,1);
    long long fail=0,scans=0,screened=0;
    vector<int> reservoir;
    for(int i=0;i<(int)D.size();++i)if(!works(D[i],first)){
        ++fail;if(fail<=96)reservoir.push_back(i);
        else{int h=uniform_int_distribution<int>(0,fail-1)(rng);if(h<96)reservoir[h]=i;}
    }
    cout<<"initial t="<<t;print(first);cout<<" pass="<<D.size()-fail<<" fail="<<fail<<endl;
    if(!fail)return;
    hard=reservoir;
    vector<Template> options;
    for(int z=0;z<(1<<(2*(t-1)));++z){
        string w="01";int x=z;bool bad=false;U colors=3;
        for(int j=2;j<=t;++j){
            int c=x&3;x>>=2;w+=char('0'+c);
            if((c==3 && !(colors&4)) || w[j]==w[j-2])bad=true;
            colors|=bit(c);
        }
        if(bad || w.back()=='0')continue;
        Template tmp(w,0,0,1);
        for(int side=0;side<(1<<(int)tmp.Q.size());++side)
            for(auto [a,b]:{pair{0,1},pair{3,1},pair{1,2},pair{0,2},
                            pair{3,2},pair{4,1},pair{4,2}})
                options.emplace_back(w,side,a,b);
    }
    auto rank=[](const Template &q){
        int mid=min(pc(q.side),int(q.Q.size())-pc(q.side));
        return make_tuple(mid,q.a==4,q.w,q.side,q.a,q.b);
    };
    sort(options.begin(),options.end(),[&](const auto &a,const auto &b){return rank(a)<rank(b);});
    shuffle(randoms.begin(),randoms.end(),rng);
    auto st=chrono::steady_clock::now();
    for(const auto &q:options){
        if(chrono::duration<double>(chrono::steady_clock::now()-st).count()>42){
            cout<<"alternative-screen time budget reached"<<endl;break;
        }
        ++screened;bool ok=true;
        for(int i:hard)if(!works(D[i],q)){ok=false;break;}
        if(!ok)continue;
        for(int i:randoms)if(!works(D[i],q)){ok=false;break;}
        if(!ok)continue;
        ++scans;
        for(int i=0;i<(int)D.size();++i)if(!works(D[i],q)){
            hard.insert(hard.begin(),i);ok=false;break;
        }
        if(ok){
            cout<<"universal t="<<t;print(q);cout<<" pass="<<D.size()
                <<" alternatives="<<screened<<" scans="<<scans<<endl;return;
        }
    }
    cout<<"no alternative universal t="<<t<<" screened="<<screened<<"/"<<options.size()
        <<" post-screen scans="<<scans<<" failing initial sectors="<<fail<<endl;
}
int main(){
    for(int p=0;p<5;++p)for(int q=0;q<16;++q)for(int c=0;c<4;++c)
        if(q&bit(c))image[p][q]|=bit(perm[p][c]);
    generate();for(int t:{3,4,5})test(t);
}
'''
with tempfile.TemporaryDirectory(prefix="seam-") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","run.cpp","-o","run"],
                   cwd=p,check=True)
    subprocess.run(["./run"],cwd=p,check=True,timeout=275)
```
