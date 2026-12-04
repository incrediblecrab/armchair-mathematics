```python
import os
import subprocess
import tempfile

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Z = __int128_t;
using ll = long long;
ll bin[25][25];
ll choose(int n,int k) {return 0<=k && k<=n ? bin[n][k] : 0;}
string dec(Z x) {
    if(x<0) return "-"+dec(-x);
    if(x<10) return string(1,char('0'+int(x)));
    return dec(x/10)+char('0'+int(x%10));
}
Z add(Z a,Z b) {Z c; if(__builtin_add_overflow(a,b,&c)) abort(); return c;}
Z mul(Z a,Z b) {Z c; if(__builtin_mul_overflow(a,b,&c)) abort(); return c;}
ll newton[5][2][5][5];
struct UW {int u;ll w;};
vector<UW> unions[7][7];
using Key=array<int,4>; // selected unbounded power, n-selection, A-selection, free-pool shift
struct Term {Key k;ll w;};
struct Fiber {bool used=false;array<Z,5> w{};};
static Fiber fibers[13*13*13*32];
struct Stats {ll slots=0,both=0,fib=0,mixed=0,pos=0,neg=0;};
void test(bool is34,int d,int d4,int m,int B,int C,int F,int fixed,int b4,Stats &st) {
    // fixed=b3 for profile 34, b5 for profile 45; d=d3 or d5, respectively.
    ++st.slots;
    map<Key,ll> row[3];
    for(int p=0;p<=6;++p) for(int q=0;q<=min(B,6-p);++q)
    for(int r=0;r<=6-p-q;++r) {
        int f=6-p-q-r,l=p+r;
        if(f>F || (is34?p>m:r>C)) continue;
        ll w0=choose(B,q)*choose(F,f)*(is34?choose(m,p):choose(C,r));
        for(int j=0;j<=q+r;++j) for(int v=0;v<=f;++v) {
            int J=j+v;
            // Use binom(n,n-z) for 34 and binom(n,z) for 45.
            int ns=is34?p+J-m-d:6-d-B-C-p-J;
            if(ns<0) continue;
            ll w1=w0*choose(q+r,j)*choose(f,v);
            for(int t=0;t<=l;++t) {
                // Pick t copies of x2*x4 in U^l; combine the others with pool 4.
                int as=6-B-F-d4-t;
                if(as<0 || l-t<d4) continue;
                ll w2=w1*choose(l,t);
                for(int o=-1;o<=1;++o) {
                    ll w=w2*choose(l-t-d4,b4+o+l)*
                        (is34?choose(J-d,fixed+o+p+J):choose(f-v-d,fixed+o));
                    if(!w) continue;
                    int extra=is34?f-v:J;
                    for(int e=0;e<=extra;++e) {
                        int shift=is34?o-e:o+p+e;
                        row[o+1][{is34?r:p,ns,as,shift}]+=w*choose(extra,e);
                    }
                }
            }
        }
    }
    if(row[0].empty() || row[2].empty()) return;
    ++st.both;
    vector<Term> terms[3];
    for(int h=0;h<3;++h) for(auto &kv:row[h]) terms[h].push_back({kv.first,kv.second});
    vector<int> touched;
    for(int side=0;side<2;++side) {
        for(auto &x:terms[1-side]) for(auto &y:terms[1+side]) {
            int s=x.k[3]+y.k[3], k=abs(x.k[3]-y.k[3])/2;
            assert(k<=4 && -16<=s && s<16);
            Z weight=Z(x.w)*y.w*(side?-1:1);
            for(UW a:unions[x.k[0]][y.k[0]]) for(UW b:unions[x.k[1]][y.k[1]]) {
                Z wab=weight*a.w*b.w;
                for(UW c:unions[x.k[2]][y.k[2]]) {
                    int id=(((13*a.u+b.u)*13+c.u)*32+s+16);
                    Fiber &g=fibers[id];
                    if(!g.used) {g.used=true;touched.push_back(id);}
                    g.w[k]=add(g.w[k],wab*c.w);
                }
            }
        }
    }
    for(int id:touched) {
        Fiber &g=fibers[id];
        int J=4;
        while(J>=0 && !g.w[J]) --J;
        if(J>=0) {
            ++st.fib;
            if(*min_element(g.w.begin(),g.w.end())<0) ++st.mixed;
            for(int t=0;t<=J;++t) {
                Z c=0;
                for(int k=0;k<=J;++k)
                    c=add(c,mul(g.w[k],newton[J][id%2][k][t]));
                if(c>0) ++st.pos;
                if(c<0 && ++st.neg==1) {
                    cout<<"first basis obstruction (not a row violation): profile "
                        <<(is34?34:45)<<" d,d4,m,B,C,F,fixed,b4,id,J,t,c = "
                        <<d<<" "<<d4<<" "<<m<<" "<<B<<" "<<C<<" "<<F<<" "
                        <<fixed<<" "<<b4<<" "<<id<<" "<<J<<" "<<t<<" "<<dec(c)<<"\n";
                }
            }
        }
        g=Fiber{};
    }
}
int main() {
    for(int n=0;n<25;++n) {bin[n][0]=bin[n][n]=1;
        for(int k=1;k<n;++k) bin[n][k]=bin[n-1][k-1]+bin[n-1][k];}
    for(int a=0;a<=6;++a) for(int b=0;b<=6;++b)
        for(int u=max(a,b);u<=a+b;++u)
            unions[a][b].push_back({u,choose(u,a)*choose(a,a+b-u)});
    for(int J=0;J<=4;++J) for(int pi=0;pi<2;++pi) for(int k=0;k<=J;++k) {
        ll P[5]{};
        for(int v=0;v<=J;++v) {
            P[v]=1;
            for(int a=0;a<k;++a) P[v]*=v-a;
            for(int a=k;a<J;++a) P[v]*=v+pi+1+a;
        }
        for(int t=0;t<=J;++t) {
            newton[J][pi][k][t]=P[0];
            for(int h=0;h<J-t;++h) P[h]=P[h+1]-P[h];
        }
    }
    for(int mode:{34,45}) {
        Stats all;
        cout<<"profile "<<mode<<": (d3 or d5, d4): slots, both endpoints formally nonempty, nonzero fibers, raw mixed/negative, positive basis, negative basis\n";
        for(int d=1;d<=4;++d) for(int d4=1;d4<=4;++d4) {
            Stats st;
            for(int B=0;B<=6-d4;++B) for(int F=0;B+F<=6-d4;++F)
            for(int power=0;power<=(mode==34?6-d:6-d-B);++power)
            for(int b4=-5;b4<=-d4-1;++b4)
            for(int h=1;h<=5-d;++h)
                test(mode==34,d,d4,mode==34?power:-1,B,mode==45?power:-1,F,
                     mode==34?h-6:h,b4,st);
            cout<<d<<","<<d4<<": "<<st.slots<<" "<<st.both<<" "<<st.fib<<" "
                <<st.mixed<<" "<<st.pos<<" "<<st.neg<<"\n";
            all.slots+=st.slots;all.both+=st.both;all.fib+=st.fib;
            all.mixed+=st.mixed;all.pos+=st.pos;all.neg+=st.neg;
        }
        cout<<"TOTAL "<<mode<<": "<<all.slots<<" "<<all.both<<" "<<all.fib<<" "
            <<all.mixed<<" "<<all.pos<<" "<<all.neg<<endl;
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    path = os.path.join(td, "simultaneous")
    subprocess.run(["g++", "-std=c++17", "-O3", "-x", "c++", "-", "-o", path],
                   input=src, text=True, check=True)
    subprocess.run([path], check=True)
```
