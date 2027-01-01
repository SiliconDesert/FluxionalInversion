import math
p={}; out=[]
S={0:1.0}
for n in range(1,201):
    T={}
    for D,q in S.items():
        for d in range(2,700):
            N=D+d
            if 2**N > 9**n: break
            T[N]=T.get(N,0)+q*(d-1)/2**d
    S=T
    if n in (1,2,5,10,20,50,100,200): print(n,sum(S.values()))
