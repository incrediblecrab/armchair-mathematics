```python
from pathlib import Path
import base64, shutil, subprocess, tempfile, zlib

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Row=array<int,16>;
int A[81][81], N[81], D[81][4], dotp[81][81];
vector<int> normals;
int mod(int x){return (x%3+3)%3;}

struct Cap {
    vector<int> p,lab,frame;
    array<int,81> col,chart;
    string key;
    Cap(vector<int> a):p(a) {
        sort(p.begin(),p.end());
        int h=p.size(); col.fill(-1);
        vector<string> sig(h);
        for(int v:normals){
            int c[3]={};
            for(int x:p) ++c[dotp[v][x]];
            for(int i=0;i<h;++i){
                int j=dotp[v][p[i]];
                sig[i]+=char(8*c[j]+min(c[(j+1)%3],c[(j+2)%3]));
            }
        }
        for(auto &s:sig) sort(s.begin(),s.end());
        vector<int> ord(h); iota(ord.begin(),ord.end(),0);
        sort(ord.begin(),ord.end(),[&](int i,int j){return sig[i]<sig[j];});
        int k=0; lab.resize(h);
        for(int j=0;j<h;++j){
            int i=ord[j];
            if(j && sig[i]!=sig[ord[j-1]]) ++k;
            col[p[i]]=lab[i]=k; key+=sig[i];
        }
    }
    void frameit(){
        int h=p.size(),freq[12]={};
        for(int c:lab) ++freq[c];
        vector<int> ord(h); iota(ord.begin(),ord.end(),0);
        stable_sort(ord.begin(),ord.end(),[&](int i,int j){return freq[lab[i]]<freq[lab[j]];});
        chart[0]=p[ord[0]]; frame={ord[0]};
        for(int m=1;m<81;m*=3){
            int i=-1;
            for(int j:ord) if(find(chart.begin(),chart.begin()+m,p[j])==chart.begin()+m){
                i=j;break;
            }
            assert(i>=0); frame.push_back(i);
            int v=A[p[i]][N[chart[0]]];
            for(int t=0;t<m;++t){
                chart[m+t]=A[chart[t]][v];chart[2*m+t]=A[chart[m+t]][v];
            }
        }
    }
};

struct Match {
    const Cap &a,&b;
    array<int,81> im;
    bool rec(int lev,int m){
        if(m==81) return true;
        for(int x:b.p){
            if(b.col[x]!=a.lab[a.frame[lev]] ||
               find(im.begin(),im.begin()+m,x)!=im.begin()+m) continue;
            bool ok=true;int v=A[x][N[im[0]]];
            for(int i=0;i<m && ok;++i){
                int y=im[m+i]=A[im[i]][v],z=im[2*m+i]=A[y][v];
                ok=(b.col[y]==a.col[a.chart[m+i]] && b.col[z]==a.col[a.chart[2*m+i]]);
            }
            if(ok && rec(lev+1,3*m)) return true;
        }
        return false;
    }
    bool run(){
        for(int x:b.p) if(b.col[x]==a.lab[a.frame[0]]){
            im[0]=x;if(rec(1,1)) return true;
        }
        return false;
    }
};

vector<Row> sixes(const vector<int>&p){
    int h=p.size(); vector<Row> ans;Row e{};
    auto rec=[&](auto&& self,int i,int left,int v)->void{
        if(left>2*(h-i)) return;
        if(i==h){
            if(left || v) return;
            Row r=e;
            for(int j=0;j<4;++j){
                int s=0;for(int t=0;t<h;++t)s+=r[t]*D[p[t]][j];
                assert(s%3==0);r[h+j]=s/3;
            }
            ans.push_back(r);return;
        }
        for(int k=0;k<=2 && k<=left;++k){
            e[i]=k;self(self,i+1,left-k,v);v=A[v][p[i]];
        }
    };
    rec(rec,0,6,0);return ans;
}

// A lift is g_i = digits(p_i)+3*b_i. A one-hole failure requires
// every admissible six-count row e to satisfy e*b = -hole - carry(e).
bool consistent(const vector<Row>&six,int h,int bad,int hole){
    Row piv[12]={};
    for(Row r:six) if(r[bad]<=1){
        for(int j=0;j<4;++j) r[h+j]=mod(-D[hole][j]-r[h+j]);
        int c=0;
        for(;c<h;++c) if(r[c]){
            if(!piv[c][c]){
                int f=r[c];
                for(int j=c;j<h+4;++j) piv[c][j]=f*r[j]%3;
                break;
            }
            int f=r[c];
            for(int j=c;j<h+4;++j) r[j]=(r[j]+(3-f)*piv[c][j])%3;
        }
        if(c==h) for(int j=0;j<4;++j) if(r[h+j]) return false;
    }
    return true;
}

struct Stats {int one=0,para=0,linear=0,surv=0; } st[12];
void test(const Cap &cap){
    const vector<int>&p=cap.p;int h=p.size(),d=15-h;
    vector<Row> six;
    vector<pair<int,int>> pairs[81],parallel;
    for(int i=0;i<h;++i) for(int j=0;j<i;++j){
        int v=A[p[i]][p[j]],m=(1<<i)|(1<<j);
        for(auto [k,l]:pairs[v]){
            int b=(1<<k)|(1<<l);assert(!(b&m));
            parallel.push_back({m|b,v});
        }
        pairs[v].push_back({i,j});
    }
    for(int mask=0;mask<(1<<h);++mask){
        if(__builtin_popcount((unsigned)mask)!=d)continue;
        vector<int> t=p;
        for(int i=0;i<h;++i) if(mask>>i&1)t.push_back(p[i]);
        int total=0;for(int x:t)total=A[total][x];
        bool hit=false;
        for(int i=2;i<15 && !hit;++i)for(int j=1;j<i && !hit;++j){
            int need=A[total][N[A[t[i]][t[j]]]];
            hit=find(t.begin(),t.begin()+j,need)!=t.begin()+j;
        }
        if(hit)continue;
        bool ten[81]={};
        for(int i=4;i<15;++i)for(int j=3;j<i;++j){
            int a=A[t[i]][t[j]];
            for(int k=2;k<j;++k){
                int b=A[a][t[k]];
                for(int l=1;l<k;++l){
                    int c=A[b][t[l]];
                    for(int e=0;e<l;++e) ten[A[total][N[A[c][t[e]]]]]=true;
                }
            }
        }
        int cov=count(ten,ten+81,true);
        if(cov==81)continue;
        assert(cov==80);
        int hole=find(ten,ten+81,false)-ten;
        ++st[h].one;
        if(six.empty())six=sixes(p);
        assert(!six.empty());
        int survives=0;
        for(int bad=0;bad<h;++bad){
            assert(any_of(six.begin(),six.end(),[&](const Row&r){return r[bad]<2;}));
            bool simple=false;
            for(auto [m,v]:parallel)if(!(m>>bad&1) && v!=N[hole])simple=true;
            bool sol=consistent(six,h,bad,hole);
            assert(!(simple && sol));
            if(simple)++st[h].para;
            else if(!sol)++st[h].linear;
            else {++st[h].surv;survives|=1<<bad;}
        }
        if(survives){
            cout<<"S "<<h<<" "<<mask<<" "<<hole<<" "<<survives;
            for(int x:p)cout<<" "<<x;
            cout<<"\n";
        }
    }
}

int main(){
    for(int x=0;x<81;++x){
        int t=x;for(int j=0;j<4;++j){D[x][j]=t%3;t/=3;}
    }
    for(int x=0;x<81;++x)for(int y=0;y<81;++y){
        int t=0,s=0;
        for(int j=3;j>=0;--j){t=3*t+(D[x][j]+D[y][j])%3;s+=D[x][j]*D[y][j];}
        A[x][y]=t;dotp[x][y]=s%3;if(!t)N[x]=y;
    }
    for(int x=1;x<81;++x)if(x<N[x])normals.push_back(x);
    vector<Cap> layer;layer.emplace_back(vector<int>{0,1,3,9,27});layer[0].frameit();
    int expected[]={0,0,0,0,0,1,4,9,30,90,267,670};
    for(int h=5;h<=11;++h){
        assert((int)layer.size()==expected[h]);
        if(h>=8)for(auto &a:layer)test(a);
        if(h==11)break;
        vector<Cap> next;unordered_map<string,vector<int>> bins;
        for(auto &a:layer){
            bool blocked[81]={};
            for(int i=0;i<h;++i){
                blocked[a.p[i]]=true;
                for(int j=0;j<i;++j)blocked[N[A[a.p[i]][a.p[j]]]]=true;
            }
            for(int x=0;x<81;++x)if(!blocked[x]){
                auto p=a.p;p.push_back(x);Cap b(p);
                auto &ids=bins[b.key];bool known=false;
                for(int i:ids)if(Match{next[i],b,{}}.run()){known=true;break;}
                if(!known){b.frameit();ids.push_back(next.size());next.push_back(move(b));}
            }
        }
        layer=move(next);
    }
    int expOne[]={14,159,406,180};
    for(int h=8;h<=11;++h){
        auto &s=st[h];assert(s.one==expOne[h-8]);
        assert(h*s.one==s.para+s.linear+s.surv);
        cout<<"h="<<h<<" one_hole_labelled="<<s.one<<" defects="<<h*s.one
            <<" parallelogram="<<s.para<<" linear_only="<<s.linear
            <<" carrier_lift_survivors="<<s.surv<<"\n";
    }
}
'''
with tempfile.TemporaryDirectory(prefix="w15-linear-", dir=".") as name:
    work = Path(name).resolve()
    (work / "check.cpp").write_text(src)
    cxx = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cxx, "-O3", "-std=c++17", "check.cpp", "-o", "check"], cwd=work, check=True)
    lines = subprocess.check_output([str(work / "check")], text=True).splitlines()
    survivors = [s for s in lines if s.startswith("S ")]
    print("\n".join(s for s in lines if not s.startswith("S ")))
    if survivors:
        print("Survivor format: S h doubled_mask ten_hole badmask points...")
        print("First survivor:", survivors[0])
        print("All survivor rows, zlib+base85:")
        print(base64.b85encode(zlib.compress("\n".join(survivors).encode(), 9)).decode())
```
