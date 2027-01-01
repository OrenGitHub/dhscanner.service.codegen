FROM haskell:9.14.1-bookworm
WORKDIR /codegen
COPY dhscanner.cabal dhscanner.cabal
RUN cabal update
RUN cabal build --only-dependencies
COPY src src
RUN cabal build --ghc-options='-optl-static -optl-pthread -rtsopts "-with-rtsopts=-N8 -A64m -qg"' && \
    cp "$(cabal list-bin codegen)" /usr/local/bin/codegen
# not `cabal run` : without the --ghc-options above it would rebuild on start
CMD ["/usr/local/bin/codegen"]
