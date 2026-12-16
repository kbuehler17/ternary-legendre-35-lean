import sys
from math import gcd
L=35
def ops(w):
    out=set()
    for u in range(1,L):
        if gcd(u,L)!=1: continue
        d=[w[(u*j)%L] for j in range(L)]
        for s in range(L):
            e=d[s:]+d[:s]
            for c in range(3):
                for m in (1,2):  # m=2 is conjugation
                    out.add(tuple((m*x+c)%3 for x in e))
    return out
def can(A,B):
    # canonical form under common decimation, swap, common conjugation, common reversal; per-word shift and constant multiple
    best=None
    for u in range(1,L):
        if gcd(u,L)!=1: continue
        dA=[A[(u*j)%L] for j in range(L)]; dB=[B[(u*j)%L] for j in range(L)]
        for X,Y in ((dA,dB),(dB,dA)):
          for M in (1,2):
            for f in (lambda w:w, lambda w:w[::-1]):
                fx=f(X); fy=f(Y)
                cx=min(tuple((m*x+c)%3 for x in fx[s:]+fx[:s]) for s in range(L) for c in range(3) for m in (M,))
                cy=min(tuple((m*x+c)%3 for x in fy[s:]+fy[:s]) for s in range(L) for c in range(3) for m in (M,))
                k=(cx,cy)
                if best is None or k<best: best=k
    return best
P=lambda s:[int(c) for c in s]
ours=(P("00120000122111022122202102220101111"),P("00212100120221021112202020120112101"))
wu=(P("02021220020100021222201110110121211"),P("01222010111021021121200221100200122"))
print("equivalent:",can(*ours)==can(*wu))
